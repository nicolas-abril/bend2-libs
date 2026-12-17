# The header scanner's step over the file (reader.bend's st_scan at
# AScan; laws source_complete / source_rejected; gralha-deflate's
# PROOF-PLAN.md, "Streaming"). The input window holds the file z's N bytes
# from I (gsj's ZW, packed at depth d); the reader is at its byte P where
# z goes on with X, the rest of a member's header from the scanner's phase
# h (gsv: the scan goes on through X and ends in HEnd; X's bytes are
# bytes), then R. SQ.w: X whole in the window, the scan stops at its end q
# = P + |X| (QV) and then: at the input's end (SQ.t) or with 1024 bytes
# after q (SQ.f), the member's deflate data at q; else (SQ.r) more input,
# the scanner kept at q with its header done (HEnd). SQ.c: the window ends
# inside X: the scan reads to the window's end N in the phase of X's first
# N - P bytes Y, still open, and asks for input; SQ.k: what is left of
# the header then, X's bytes past Y (z from I + N goes on with them, the
# scan goes on through them from Y's phase and ends in HEnd). The header
# CRC so far and the CRC16's check come in as crc and cnt from a valid
# phase (ghs hv): sc_end's run over the bytes read is ghs's hcs (ght SE);
# SQ.w with hcs flagging nothing (hok) is sc_at's good case, SQ.c keeps
# hcs's CRC and check (SQ.k6 / SQ.k7: still valid, still nothing flagged
# at the end).
import Base
import ../../deflate/SPEC.bend as Sp
import ../../deflate/deflate.bend as D
import ../../deflate/window.bend as Wn
import ../reader.bend as Rr
import ./gch2.bend as H2
import ./gch4.bend as Gh4
import ./gsh.bend as Gh
import ./gsk.bend as Gk
import ./gsj.bend as Gj
import ./gsl.bend as Gl
import ./gsv.bend as Gv
import ./ghs.bend as Gs
import ./ght.bend as Gt
import ./ghw.bend as Gw
import ../../deflate/proof/wfill.bend as Wf
import ../../deflate/proof/wput.bend as Wp
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/divmod.bend as DM
import ../../byte-words/lists.bend as BL

# Small facts
# -----------

def CNL(u: Nat, +a: Nat, +b: Nat, +h: {Nat.is_lt(Nat.add(u, a), Nat.add(u, b)) == False{} : Bool}) -> {Nat.is_lt(a, b) == False{} : Bool}:
  match u:
    case 0n:
      h
    case 1n+(+p):
      CNL(p, a, b, h)

# b below a: a - b is not 0
def SUBP(a: Nat, b: Nat, +h: {Nat.is_lt(b, a) == True{} : Bool}) -> {Nat.is_lt(0n, Nat.sub(a, b)) == True{} : Bool}:
  match a:
    case 0n:
      Nt.lt0.no({Nat.is_lt(0n, Nat.sub(0n, b)) == True{} : Bool}, b, h)
    case 1n+(+x):
      match b:
        case 0n:
          {==}
        case 1n+(+y):
          SUBP(x, y, h)

def DA(H: List<&2, U32>, +R: List<&2, U32>) -> {List.drop(&2, U32, BL.app(H, R), Pk.lenn(H)) == R : List<&2, U32>}:
  match H:
    case Nil{}:
      Gj.D0(R)
    case Con{+h, +t}:
      DA(t, R)

# a not empty list's phase is open
def OPN(X2: List<&2, U32>, +Y: List<&2, U32>, +flg: U32, +h: Rr.Hp, +hg: {Gv.gor(BL.app(Y, X2), flg, h, Rr.hs_open(h)) == True{} : Bool}, +hne: {Nat.is_lt(0n, Pk.lenn(X2)) == True{} : Bool}) -> {Rr.hs_open(Gv.hkh(Y, flg, h)) == True{} : Bool}:
  match X2:
    case Nil{}:
      Nt.clash.ft({Rr.hs_open(Gv.hkh(Y, flg, h)) == True{} : Bool}, hne)
    case Con{+x, +X3}:
      Gv.CK.o(Y, x, X3, flg, h, hg)

# The window's split at P
# -----------------------

# the window is its first P bytes, then z's from I + P
def WS(+z: List<&2, U32>, +I: Nat, +N: Nat, +P: Nat, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hPN: {Nat.is_lt(N, P) == False{} : Bool}, +X: List<&2, U32>, +R: List<&2, U32>, +hY: {List.drop(&2, U32, z, Nat.add(I, P)) == BL.app(X, R) : List<&2, U32>}) -> {Gj.ZW(z, I, N) == BL.app(Gj.WP(z, I, P), List.take(&2, U32, BL.app(X, R), Nat.sub(N, P))) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, Gj.ZW(z, I, N), BL.app(Gj.WP(z, I, P), List.take(&2, U32, List.drop(&2, U32, z, Nat.add(I, P)), Nat.sub(N, P))), BL.app(Gj.WP(z, I, P), List.take(&2, U32, BL.app(X, R), Nat.sub(N, P))),
    Gj.WSP(z, I, N, P, hzI, hPN),
    Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(Gj.WP(z, I, P), List.take(&2, U32, l, Nat.sub(N, P))), List.drop(&2, U32, z, Nat.add(I, P)), BL.app(X, R), hY))

# Exported: X's end q in the window is P + |X| when X fits
def QV(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hW: {Nat.is_lt(Nat.add(N, 15n), Lk.Bd(d)) == True{} : Bool}, +P: Nat, +p: U32, +hp: {U32.to_nat(p) == P : Nat}, +hPN: {Nat.is_lt(N, P) == False{} : Bool}, +X: List<&2, U32>, +hX: {Nat.is_lt(N, Nat.add(P, Pk.lenn(X))) == False{} : Bool}) -> {U32.to_nat(Lk.posn(X, p)) == Nat.add(P, Pk.lenn(X)) : Nat}:
  +WP = Gj.WP(z, I, P)
  +eL = Equal.trans(Nat, Pk.lenn(BL.app(WP, X)), Nat.add(Pk.lenn(WP), Pk.lenn(X)), Nat.add(P, Pk.lenn(X)), Lk.lenn.app(WP, X), Equal.cong(Nat, Nat, v => Nat.add(v, Pk.lenn(X)), Pk.lenn(WP), P, Gj.WPL(z, I, N, P, hzI, hPN)))
  +hNB = Nt.lelt(N, Nat.add(N, 15n), Lk.Bd(d), Nt.le.addr(N, 15n), hW)
  +hb = Nt.lt.rw(Pk.lenn(BL.app(WP, X)), Nat.add(P, Pk.lenn(X)), Lk.Bd(d), eL, Nt.le.lt(Nat.add(P, Pk.lenn(X)), N, Lk.Bd(d), Nt.nlt.le(Nat.add(P, Pk.lenn(X)), N, hX), hNB))
  Equal.trans(Nat, U32.to_nat(Lk.posn(X, p)), Pk.lenn(BL.app(WP, X)), Nat.add(P, Pk.lenn(X)), H2.PO(d, h2, X, WP, p, Gl.HW(d, hd, h2, z, I, N, n, hn, hzI, hW, P, p, hp, hPN), hb), eL)

# The header whole in the window
# ------------------------------

# Exported: X whole in the window: the scan stops at X's end
def SQ.w(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hW: {Nat.is_lt(Nat.add(N, 15n), Lk.Bd(d)) == True{} : Bool}, +P: Nat, +p: U32, +hp: {U32.to_nat(p) == P : Nat}, +hPN: {Nat.is_lt(N, P) == False{} : Bool}, +flg: U32, +h: Rr.Hp, +crc: U32, +cnt: U32, +X: List<&2, U32>, +R: List<&2, U32>, +hY: {List.drop(&2, U32, z, Nat.add(I, P)) == BL.app(X, R) : List<&2, U32>}, +hg: {Gv.gor(X, flg, h, Rr.hs_open(h)) == True{} : Bool}, +hb: {Sp.is_bytes(X) == True{} : Bool}, +he: {Gv.hkh(X, flg, h) == Rr.HEnd{} : Rr.Hp}, +hvh: {Gs.hv(flg, h) == True{} : Bool}, +hok: {U32.is_eq(Gw.hbad(Gs.hcs(X, flg, h, (crc, cnt))), 0) == True{} : Bool}, -out: Array<U32>, +pos: U32, +total: U32, +eof: Bool, +hX: {Nat.is_lt(N, Nat.add(P, Pk.lenn(X))) == False{} : Bool}) -> {Rr.st_scan(Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, out, pos), flg, h, crc, cnt, total, eof) == Rr.sc_at(False{}, True{}, H2.AZ(d, Gj.ZW(z, I, N)), out, Lk.posn(X, p), pos, n, flg, Rr.HEnd{}, 0, 0, total, eof) : Rr.Rd}:
  +K = Nat.sub(N, P)
  +LX = Pk.lenn(X)
  +eK = DM.add_sub(P, N, hPN)
  +hKX = CNL(P, K, LX, Wf.RWL(Nat.add(P, K), N, Nat.add(P, LX), False{}, eK, hX))
  +j = Nat.sub(K, LX)
  +eKj = DM.add_sub(LX, K, hKX)
  +eT = Equal.trans(List<&2, U32>, List.take(&2, U32, BL.app(X, R), K), List.take(&2, U32, BL.app(X, R), Nat.add(LX, j)), BL.app(X, List.take(&2, U32, R, j)),
    Equal.cong(Nat, List<&2, U32>, k => List.take(&2, U32, BL.app(X, R), k), K, Nat.add(LX, j), Equal.sym(Nat, Nat.add(LX, j), K, eKj)), Gh.TKA(X, R, j))
  +WP = Gj.WP(z, I, P)
  +hz = Equal.trans(List<&2, U32>, Gj.ZW(z, I, N), BL.app(WP, List.take(&2, U32, BL.app(X, R), K)), BL.app(WP, BL.app(X, List.take(&2, U32, R, j))),
    WS(z, I, N, P, hzI, hPN, X, R, hY), Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(WP, l), List.take(&2, U32, BL.app(X, R), K), BL.app(X, List.take(&2, U32, R, j)), eT))
  +hL = Gh.L15(Pk.lenn(Gj.ZW(z, I, N)), Lk.Bd(d), Gl.HL15(d, hd, h2, z, I, N, n, hn, hzI, hW, P, p, hp, hPN))
  -A = H2.AZ(d, Gj.ZW(z, I, N))
  +q = Lk.posn(X, p)
  +R2 = List.take(&2, U32, R, j)
  +hwp = Gl.HW(d, hd, h2, z, I, N, n, hn, hzI, hW, P, p, hp, hPN)
  Equal.trans(Rr.Rd, Rr.st_scan(Rr.at_byte(A, p, n, out, pos), flg, h, crc, cnt, total, eof), Rr.sc_end(Gv.hzw(A, (q, Rr.HEnd{})), out, p, h, crc, cnt, pos, n, flg, total, eof), Rr.sc_at(False{}, True{}, A, out, q, pos, n, flg, Rr.HEnd{}, 0, 0, total, eof),
    Gv.SC.w(d, hd, h2, Gj.ZW(z, I, N), hL, n, Gl.HN(d, hd, h2, z, I, N, n, hn, hzI, hW, P, p, hp, hPN), WP, X, R2, hz, p, hwp, out, pos, flg, h, crc, cnt, total, eof, hg, hb, he),
    Equal.trans(Rr.Rd, Rr.sc_end(Gv.hzw(A, (q, Rr.HEnd{})), out, p, h, crc, cnt, pos, n, flg, total, eof), Rr.sc_hc(Gt.hcz(A, Gs.hcs(X, flg, h, (crc, cnt))), out, q, Rr.HEnd{}, pos, n, flg, total, eof), Rr.sc_at(False{}, True{}, A, out, q, pos, n, flg, Rr.HEnd{}, 0, 0, total, eof),
      Gt.SE.w(d, hd, h2, Gj.ZW(z, I, N), hL, WP, X, R2, hz, p, hwp, hb, out, pos, n, flg, h, crc, cnt, total, eof, hg, hvh, he),
      Gw.SOK(A, Gs.hcs(X, flg, h, (crc, cnt)), hok, out, q, pos, n, flg, total, eof)))

# Exported: ... at the input's end: the member's deflate data at q
def SQ.t(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hW: {Nat.is_lt(Nat.add(N, 15n), Lk.Bd(d)) == True{} : Bool}, +P: Nat, +p: U32, +hp: {U32.to_nat(p) == P : Nat}, +hPN: {Nat.is_lt(N, P) == False{} : Bool}, +flg: U32, +h: Rr.Hp, +crc: U32, +cnt: U32, +X: List<&2, U32>, +R: List<&2, U32>, +hY: {List.drop(&2, U32, z, Nat.add(I, P)) == BL.app(X, R) : List<&2, U32>}, +hg: {Gv.gor(X, flg, h, Rr.hs_open(h)) == True{} : Bool}, +hb: {Sp.is_bytes(X) == True{} : Bool}, +he: {Gv.hkh(X, flg, h) == Rr.HEnd{} : Rr.Hp}, +hvh: {Gs.hv(flg, h) == True{} : Bool}, +hok: {U32.is_eq(Gw.hbad(Gs.hcs(X, flg, h, (crc, cnt))), 0) == True{} : Bool}, -out: Array<U32>, +pos: U32, +total: U32, +hX: {Nat.is_lt(N, Nat.add(P, Pk.lenn(X))) == False{} : Bool}) -> {Rr.st_scan(Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, out, pos), flg, h, crc, cnt, total, True{}) == Rr.Rd{Wn.Wz{D.Br{H2.AZ(d, Gj.ZW(z, I, N)), Lk.posn(X, p), n, 0, 0}, out, pos, Wn.PHead{}, False{}}, 0, 0, total, pos, Rr.AMem{0}, True{}, Rr.RGo{}} : Rr.Rd}:
  SQ.w(d, hd, h2, z, I, N, n, hn, hzI, hW, P, p, hp, hPN, flg, h, crc, cnt, X, R, hY, hg, hb, he, hvh, hok, out, pos, total, True{}, hX)

# q + 1024 is a U32
def Q10(+P: Nat, +LX: Nat, +N: Nat, +hX: {Nat.is_lt(N, Nat.add(P, LX)) == False{} : Bool}, +hNU: {Nat.is_lt(Nat.add(N, 1536n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Nat.add(P, LX), 1024n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  Nt.le.lt(Nat.add(Nat.add(P, LX), 1024n), Nat.add(N, 1024n), Arr.C4.Nat.up(32n, 1n), Nt.add.le.l(Nat.add(P, LX), N, 1024n, Nt.nlt.le(Nat.add(P, LX), N, hX)),
    Arr.BP.lt.trans(Nat.add(N, 1024n), Nat.add(N, 1536n), Arr.C4.Nat.up(32n, 1n), Nt.lt.addl(N, 1024n, 1536n, {==}), hNU))

# Exported: ... before the input's end with 1024 bytes after q: the
# member's deflate data at q
def SQ.f(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hW: {Nat.is_lt(Nat.add(N, 15n), Lk.Bd(d)) == True{} : Bool}, +hNU: {Nat.is_lt(Nat.add(N, 1536n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +P: Nat, +p: U32, +hp: {U32.to_nat(p) == P : Nat}, +hPN: {Nat.is_lt(N, P) == False{} : Bool}, +flg: U32, +h: Rr.Hp, +crc: U32, +cnt: U32, +X: List<&2, U32>, +R: List<&2, U32>, +hY: {List.drop(&2, U32, z, Nat.add(I, P)) == BL.app(X, R) : List<&2, U32>}, +hg: {Gv.gor(X, flg, h, Rr.hs_open(h)) == True{} : Bool}, +hb: {Sp.is_bytes(X) == True{} : Bool}, +he: {Gv.hkh(X, flg, h) == Rr.HEnd{} : Rr.Hp}, +hvh: {Gs.hv(flg, h) == True{} : Bool}, +hok: {U32.is_eq(Gw.hbad(Gs.hcs(X, flg, h, (crc, cnt))), 0) == True{} : Bool}, -out: Array<U32>, +pos: U32, +total: U32, +hf: {Nat.is_lt(N, Nat.add(Nat.add(P, Pk.lenn(X)), 1024n)) == False{} : Bool}) -> {Rr.st_scan(Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, out, pos), flg, h, crc, cnt, total, False{}) == Rr.Rd{Wn.Wz{D.Br{H2.AZ(d, Gj.ZW(z, I, N)), Lk.posn(X, p), n, 0, 0}, out, pos, Wn.PHead{}, False{}}, 0, 0, total, pos, Rr.AMem{0}, False{}, Rr.RGo{}} : Rr.Rd}:
  +LX = Pk.lenn(X)
  +A = Nat.add(P, LX)
  +q = Lk.posn(X, p)
  +hX = Nt.le.nlt(A, N, Nt.le.trans(A, Nat.add(A, 1024n), N, Nt.le.addr(A, 1024n), Nt.nlt.le(Nat.add(A, 1024n), N, hf)))
  +hq = QV(d, hd, h2, z, I, N, n, hn, hzI, hW, P, p, hp, hPN, X, hX)
  +hq10 = Gh.UA(q, 1024, A, 1024n, hq, {==}, Q10(P, LX, N, hX, hNU))
  +ok1 = Gk.ULE((q + 1024 : U32), n, Nat.add(A, 1024n), N, hq10, hn, False{}, hf)
  +ok2 = Gk.ULE(q, (q + 1024 : U32), A, Nat.add(A, 1024n), hq, hq10, False{}, Nt.le.nlt(A, Nat.add(A, 1024n), Nt.le.addr(A, 1024n)))
  Equal.trans(Rr.Rd, Rr.st_scan(Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, out, pos), flg, h, crc, cnt, total, False{}), Rr.sc_ok(Bool.and(U32.is_le((q + 1024 : U32), n), U32.is_le(q, (q + 1024 : U32))), H2.AZ(d, Gj.ZW(z, I, N)), out, q, pos, n, flg, total, False{}), Rr.Rd{Wn.Wz{D.Br{H2.AZ(d, Gj.ZW(z, I, N)), q, n, 0, 0}, out, pos, Wn.PHead{}, False{}}, 0, 0, total, pos, Rr.AMem{0}, False{}, Rr.RGo{}},
    SQ.w(d, hd, h2, z, I, N, n, hn, hzI, hW, P, p, hp, hPN, flg, h, crc, cnt, X, R, hY, hg, hb, he, hvh, hok, out, pos, total, False{}, hX),
    Equal.trans(Rr.Rd, Rr.sc_ok(Bool.and(U32.is_le((q + 1024 : U32), n), U32.is_le(q, (q + 1024 : U32))), H2.AZ(d, Gj.ZW(z, I, N)), out, q, pos, n, flg, total, False{}), Rr.sc_ok(Bool.and(True{}, U32.is_le(q, (q + 1024 : U32))), H2.AZ(d, Gj.ZW(z, I, N)), out, q, pos, n, flg, total, False{}), Rr.Rd{Wn.Wz{D.Br{H2.AZ(d, Gj.ZW(z, I, N)), q, n, 0, 0}, out, pos, Wn.PHead{}, False{}}, 0, 0, total, pos, Rr.AMem{0}, False{}, Rr.RGo{}},
      Equal.cong(Bool, Rr.Rd, c => Rr.sc_ok(Bool.and(c, U32.is_le(q, (q + 1024 : U32))), H2.AZ(d, Gj.ZW(z, I, N)), out, q, pos, n, flg, total, False{}), U32.is_le((q + 1024 : U32), n), True{}, ok1),
      Equal.cong(Bool, Rr.Rd, c => Rr.sc_ok(c, H2.AZ(d, Gj.ZW(z, I, N)), out, q, pos, n, flg, total, False{}), U32.is_le(q, (q + 1024 : U32)), True{}, ok2)))

# Exported: ... before the input's end with fewer than 1024 bytes after
# q: more input, the scanner at q with the header read (HEnd)
def SQ.r(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hW: {Nat.is_lt(Nat.add(N, 15n), Lk.Bd(d)) == True{} : Bool}, +hNU: {Nat.is_lt(Nat.add(N, 1536n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +P: Nat, +p: U32, +hp: {U32.to_nat(p) == P : Nat}, +hPN: {Nat.is_lt(N, P) == False{} : Bool}, +flg: U32, +h: Rr.Hp, +crc: U32, +cnt: U32, +X: List<&2, U32>, +R: List<&2, U32>, +hY: {List.drop(&2, U32, z, Nat.add(I, P)) == BL.app(X, R) : List<&2, U32>}, +hg: {Gv.gor(X, flg, h, Rr.hs_open(h)) == True{} : Bool}, +hb: {Sp.is_bytes(X) == True{} : Bool}, +he: {Gv.hkh(X, flg, h) == Rr.HEnd{} : Rr.Hp}, +hvh: {Gs.hv(flg, h) == True{} : Bool}, +hok: {U32.is_eq(Gw.hbad(Gs.hcs(X, flg, h, (crc, cnt))), 0) == True{} : Bool}, -out: Array<U32>, +pos: U32, +total: U32, +hX: {Nat.is_lt(N, Nat.add(P, Pk.lenn(X))) == False{} : Bool}, +hr: {Nat.is_lt(N, Nat.add(Nat.add(P, Pk.lenn(X)), 1024n)) == True{} : Bool}) -> {Rr.st_scan(Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, out, pos), flg, h, crc, cnt, total, False{}) == Rr.Rd{Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), Lk.posn(X, p), n, out, pos), 0, 0, total, pos, Rr.AScan{flg, Rr.HEnd{}}, False{}, Rr.RIn{}} : Rr.Rd}:
  +LX = Pk.lenn(X)
  +A = Nat.add(P, LX)
  +q = Lk.posn(X, p)
  +hq = QV(d, hd, h2, z, I, N, n, hn, hzI, hW, P, p, hp, hPN, X, hX)
  +hq10 = Gh.UA(q, 1024, A, 1024n, hq, {==}, Q10(P, LX, N, hX, hNU))
  +no1 = Gk.ULE((q + 1024 : U32), n, Nat.add(A, 1024n), N, hq10, hn, True{}, hr)
  Equal.trans(Rr.Rd, Rr.st_scan(Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, out, pos), flg, h, crc, cnt, total, False{}), Rr.sc_ok(Bool.and(U32.is_le((q + 1024 : U32), n), U32.is_le(q, (q + 1024 : U32))), H2.AZ(d, Gj.ZW(z, I, N)), out, q, pos, n, flg, total, False{}), Rr.Rd{Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), q, n, out, pos), 0, 0, total, pos, Rr.AScan{flg, Rr.HEnd{}}, False{}, Rr.RIn{}},
    SQ.w(d, hd, h2, z, I, N, n, hn, hzI, hW, P, p, hp, hPN, flg, h, crc, cnt, X, R, hY, hg, hb, he, hvh, hok, out, pos, total, False{}, hX),
    Equal.cong(Bool, Rr.Rd, c => Rr.sc_ok(Bool.and(c, U32.is_le(q, (q + 1024 : U32))), H2.AZ(d, Gj.ZW(z, I, N)), out, q, pos, n, flg, total, False{}), U32.is_le((q + 1024 : U32), n), False{}, no1))

# The window ends inside the header
# ---------------------------------

# Exported: the scan reads the window's N - P bytes Y of X and stops at N
# in Y's phase, open: more input (or damage at the input's end)
def SQ.c(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hW: {Nat.is_lt(Nat.add(N, 15n), Lk.Bd(d)) == True{} : Bool}, +P: Nat, +p: U32, +hp: {U32.to_nat(p) == P : Nat}, +hPN: {Nat.is_lt(N, P) == False{} : Bool}, +flg: U32, +h: Rr.Hp, +crc: U32, +cnt: U32, +X: List<&2, U32>, +R: List<&2, U32>, +hY: {List.drop(&2, U32, z, Nat.add(I, P)) == BL.app(X, R) : List<&2, U32>}, +hg: {Gv.gor(X, flg, h, Rr.hs_open(h)) == True{} : Bool}, +hb: {Sp.is_bytes(X) == True{} : Bool}, +hvh: {Gs.hv(flg, h) == True{} : Bool}, -out: Array<U32>, +pos: U32, +total: U32, +eof: Bool, +hcut: {Nat.is_lt(N, Nat.add(P, Pk.lenn(X))) == True{} : Bool}) -> {Rr.st_scan(Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, out, pos), flg, h, crc, cnt, total, eof) == Rr.Rd{Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), Lk.posn(List.take(&2, U32, X, Nat.sub(N, P)), p), n, out, pos), Gw.hc1(Gs.hcs(List.take(&2, U32, X, Nat.sub(N, P)), flg, h, (crc, cnt))), Gw.hbad(Gs.hcs(List.take(&2, U32, X, Nat.sub(N, P)), flg, h, (crc, cnt))), total, pos, Rr.AScan{flg, Gv.hkh(List.take(&2, U32, X, Nat.sub(N, P)), flg, h)}, eof, Rr.rin(eof)} : Rr.Rd}:
  +K = Nat.sub(N, P)
  +LX = Pk.lenn(X)
  +Y = List.take(&2, U32, X, K)
  +X2 = List.drop(&2, U32, X, K)
  +eK = DM.add_sub(P, N, hPN)
  +hKX = Nt.lt.addl.inv(P, K, LX, Wf.RWL(Nat.add(P, K), N, Nat.add(P, LX), True{}, eK, hcut))
  +hXK = Nt.le.nlt(K, LX, Nt.lt.le1(K, LX, hKX))
  +eT = Gh.TKB(X, R, K, hXK)
  +WP = Gj.WP(z, I, P)
  +hz = Equal.trans(List<&2, U32>, Gj.ZW(z, I, N), BL.app(WP, List.take(&2, U32, BL.app(X, R), K)), BL.app(WP, Y),
    WS(z, I, N, P, hzI, hPN, X, R, hY), Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(WP, l), List.take(&2, U32, BL.app(X, R), K), Y, eT))
  +eX = Equal.sym(List<&2, U32>, BL.app(Y, X2), X, Gh4.TD(X, K))
  +hg2 = Equal.trans(Bool, Gv.gor(BL.app(Y, X2), flg, h, Rr.hs_open(h)), Gv.gor(X, flg, h, Rr.hs_open(h)), True{}, Equal.cong(List<&2, U32>, Bool, l => Gv.gor(l, flg, h, Rr.hs_open(h)), BL.app(Y, X2), X, Equal.sym(List<&2, U32>, X, BL.app(Y, X2), eX)), hg)
  +hb2 = Equal.trans(Bool, Sp.is_bytes(BL.app(Y, X2)), Sp.is_bytes(X), True{}, Equal.cong(List<&2, U32>, Bool, l => Sp.is_bytes(l), BL.app(Y, X2), X, Equal.sym(List<&2, U32>, X, BL.app(Y, X2), eX)), hb)
  +hne = Wf.RWR(0n, Pk.lenn(X2), Nat.sub(LX, K), True{}, Wp.dlen(X, K), SUBP(LX, K, hKX))
  +hop = OPN(X2, Y, flg, h, hg2, hne)
  +hL = Gh.L15(Pk.lenn(Gj.ZW(z, I, N)), Lk.Bd(d), Gl.HL15(d, hd, h2, z, I, N, n, hn, hzI, hW, P, p, hp, hPN))
  +h1 = Gv.hkh(Y, flg, h)
  +q = Lk.posn(Y, p)
  -A = H2.AZ(d, Gj.ZW(z, I, N))
  +hz0 = Equal.trans(List<&2, U32>, Gj.ZW(z, I, N), BL.app(WP, Y), BL.app(WP, BL.app(Y, [])), hz, Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(WP, l), Y, BL.app(Y, []), Equal.sym(List<&2, U32>, BL.app(Y, []), Y, Lk.app.nil(Y))))
  +hwp = Gl.HW(d, hd, h2, z, I, N, n, hn, hzI, hW, P, p, hp, hPN)
  +hgY = Gv.CK.g(Y, X2, flg, h, hg2)
  +hbY = Gv.IBL(Y, X2, hb2)
  Equal.trans(Rr.Rd, Rr.st_scan(Rr.at_byte(A, p, n, out, pos), flg, h, crc, cnt, total, eof), Rr.sc_end(Gv.hzw(A, (q, h1)), out, p, h, crc, cnt, pos, n, flg, total, eof), Rr.Rd{Rr.at_byte(A, q, n, out, pos), Gw.hc1(Gs.hcs(Y, flg, h, (crc, cnt))), Gw.hbad(Gs.hcs(Y, flg, h, (crc, cnt))), total, pos, Rr.AScan{flg, h1}, eof, Rr.rin(eof)},
    Gv.SC.c(d, hd, h2, Gj.ZW(z, I, N), hL, n, Gl.HN(d, hd, h2, z, I, N, n, hn, hzI, hW, P, p, hp, hPN), WP, Y, hz, p, hwp, out, pos, flg, h, crc, cnt, total, eof, hgY, hbY),
    Equal.trans(Rr.Rd, Rr.sc_end(Gv.hzw(A, (q, h1)), out, p, h, crc, cnt, pos, n, flg, total, eof), Rr.sc_hc(Gt.hcz(A, Gs.hcs(Y, flg, h, (crc, cnt))), out, q, h1, pos, n, flg, total, eof), Rr.Rd{Rr.at_byte(A, q, n, out, pos), Gw.hc1(Gs.hcs(Y, flg, h, (crc, cnt))), Gw.hbad(Gs.hcs(Y, flg, h, (crc, cnt))), total, pos, Rr.AScan{flg, h1}, eof, Rr.rin(eof)},
      Gt.SE(d, hd, h2, Gj.ZW(z, I, N), hL, WP, Y, [], hz0, p, hwp, hbY, out, pos, n, flg, h, crc, cnt, total, eof, hgY, hvh),
      Gw.SCO(A, Gs.hcs(Y, flg, h, (crc, cnt)), out, q, h1, pos, n, flg, total, eof, hop)))

# What is left of the header after a cut
# --------------------------------------

# the window's part of X is shorter than X
def KXL(+P: Nat, +N: Nat, +X: List<&2, U32>, +hPN: {Nat.is_lt(N, P) == False{} : Bool}, +hcut: {Nat.is_lt(N, Nat.add(P, Pk.lenn(X))) == True{} : Bool}) -> {Nat.is_lt(Nat.sub(N, P), Pk.lenn(X)) == True{} : Bool}:
  Nt.lt.addl.inv(P, Nat.sub(N, P), Pk.lenn(X), Wf.RWL(Nat.add(P, Nat.sub(N, P)), N, Nat.add(P, Pk.lenn(X)), True{}, DM.add_sub(P, N, hPN), hcut))

# X as its first K bytes then the rest
def XS(+X: List<&2, U32>, +K: Nat) -> {X == BL.app(List.take(&2, U32, X, K), List.drop(&2, U32, X, K)) : List<&2, U32>}:
  Equal.sym(List<&2, U32>, BL.app(List.take(&2, U32, X, K), List.drop(&2, U32, X, K)), X, Gh4.TD(X, K))

# Exported: past the window, z goes on with X's bytes past the cut, then R
def SQ.k1(+z: List<&2, U32>, +I: Nat, +N: Nat, +P: Nat, +hPN: {Nat.is_lt(N, P) == False{} : Bool}, +X: List<&2, U32>, +R: List<&2, U32>, +hY: {List.drop(&2, U32, z, Nat.add(I, P)) == BL.app(X, R) : List<&2, U32>}, +hcut: {Nat.is_lt(N, Nat.add(P, Pk.lenn(X))) == True{} : Bool}) -> {List.drop(&2, U32, z, Nat.add(I, N)) == BL.app(List.drop(&2, U32, X, Nat.sub(N, P)), R) : List<&2, U32>}:
  +K = Nat.sub(N, P)
  +Y = List.take(&2, U32, X, K)
  +X2 = List.drop(&2, U32, X, K)
  +eK = DM.add_sub(P, N, hPN)
  +hXK = Nt.le.nlt(K, Pk.lenn(X), Nt.lt.le1(K, Pk.lenn(X), KXL(P, N, X, hPN, hcut)))
  +eIN = Equal.trans(Nat, Nat.add(I, N), Nat.add(I, Nat.add(P, K)), Nat.add(Nat.add(I, P), K), Equal.cong(Nat, Nat, v => Nat.add(I, v), N, Nat.add(P, K), Equal.sym(Nat, Nat.add(P, K), N, eK)), Equal.sym(Nat, Nat.add(Nat.add(I, P), K), Nat.add(I, Nat.add(P, K)), Arr.C4.Nat.add_assoc(I, P, K)))
  +e1 = Equal.trans(List<&2, U32>, List.drop(&2, U32, z, Nat.add(I, N)), List.drop(&2, U32, z, Nat.add(Nat.add(I, P), K)), List.drop(&2, U32, List.drop(&2, U32, z, Nat.add(I, P)), K),
    Equal.cong(Nat, List<&2, U32>, v => List.drop(&2, U32, z, v), Nat.add(I, N), Nat.add(Nat.add(I, P), K), eIN), Equal.sym(List<&2, U32>, List.drop(&2, U32, List.drop(&2, U32, z, Nat.add(I, P)), K), List.drop(&2, U32, z, Nat.add(Nat.add(I, P), K)), Wp.ddrop(z, Nat.add(I, P), K)))
  +e2 = Equal.trans(List<&2, U32>, List.drop(&2, U32, List.drop(&2, U32, z, Nat.add(I, P)), K), List.drop(&2, U32, BL.app(X, R), K), List.drop(&2, U32, BL.app(BL.app(Y, X2), R), K),
    Equal.cong(List<&2, U32>, List<&2, U32>, l => List.drop(&2, U32, l, K), List.drop(&2, U32, z, Nat.add(I, P)), BL.app(X, R), hY),
    Equal.cong(List<&2, U32>, List<&2, U32>, l => List.drop(&2, U32, BL.app(l, R), K), X, BL.app(Y, X2), XS(X, K)))
  +e3 = Equal.trans(List<&2, U32>, List.drop(&2, U32, BL.app(BL.app(Y, X2), R), K), List.drop(&2, U32, BL.app(Y, BL.app(X2, R)), K), List.drop(&2, U32, BL.app(Y, BL.app(X2, R)), Pk.lenn(Y)),
    Equal.cong(List<&2, U32>, List<&2, U32>, l => List.drop(&2, U32, l, K), BL.app(BL.app(Y, X2), R), BL.app(Y, BL.app(X2, R)), Lk.app.assoc(Y, X2, R)),
    Equal.cong(Nat, List<&2, U32>, k => List.drop(&2, U32, BL.app(Y, BL.app(X2, R)), k), K, Pk.lenn(Y), Equal.sym(Nat, Pk.lenn(Y), K, Wp.tlen(X, K, hXK))))
  Equal.trans(List<&2, U32>, List.drop(&2, U32, z, Nat.add(I, N)), List.drop(&2, U32, List.drop(&2, U32, z, Nat.add(I, P)), K), BL.app(X2, R), e1,
    Equal.trans(List<&2, U32>, List.drop(&2, U32, List.drop(&2, U32, z, Nat.add(I, P)), K), List.drop(&2, U32, BL.app(BL.app(Y, X2), R), K), BL.app(X2, R), e2,
      Equal.trans(List<&2, U32>, List.drop(&2, U32, BL.app(BL.app(Y, X2), R), K), List.drop(&2, U32, BL.app(Y, BL.app(X2, R)), Pk.lenn(Y)), BL.app(X2, R), e3, DA(Y, BL.app(X2, R)))))

# Exported: the scan goes on through X's bytes past the cut, from the
# phase at the cut ...
def SQ.k2(+X: List<&2, U32>, +K: Nat, +flg: U32, +h: Rr.Hp, +hg: {Gv.gor(X, flg, h, Rr.hs_open(h)) == True{} : Bool}) -> {Gv.gor(List.drop(&2, U32, X, K), flg, Gv.hkh(List.take(&2, U32, X, K), flg, h), Rr.hs_open(Gv.hkh(List.take(&2, U32, X, K), flg, h))) == True{} : Bool}:
  +Y = List.take(&2, U32, X, K)
  +X2 = List.drop(&2, U32, X, K)
  Gv.CK.r(Y, X2, flg, h, Equal.trans(Bool, Gv.gor(BL.app(Y, X2), flg, h, Rr.hs_open(h)), Gv.gor(X, flg, h, Rr.hs_open(h)), True{}, Equal.cong(List<&2, U32>, Bool, l => Gv.gor(l, flg, h, Rr.hs_open(h)), BL.app(Y, X2), X, Gh4.TD(X, K)), hg))

# ... and end the header ...
def SQ.k3(+X: List<&2, U32>, +K: Nat, +flg: U32, +h: Rr.Hp, +he: {Gv.hkh(X, flg, h) == Rr.HEnd{} : Rr.Hp}) -> {Gv.hkh(List.drop(&2, U32, X, K), flg, Gv.hkh(List.take(&2, U32, X, K), flg, h)) == Rr.HEnd{} : Rr.Hp}:
  +Y = List.take(&2, U32, X, K)
  +X2 = List.drop(&2, U32, X, K)
  Gv.CK.h(Y, X2, flg, h, Equal.trans(Rr.Hp, Gv.hkh(BL.app(Y, X2), flg, h), Gv.hkh(X, flg, h), Rr.HEnd{}, Equal.cong(List<&2, U32>, Rr.Hp, l => Gv.hkh(l, flg, h), BL.app(Y, X2), X, Gh4.TD(X, K)), he))

# ... and are bytes
def SQ.k4(+X: List<&2, U32>, +K: Nat, +hb: {Sp.is_bytes(X) == True{} : Bool}) -> {Sp.is_bytes(List.drop(&2, U32, X, K)) == True{} : Bool}:
  +Y = List.take(&2, U32, X, K)
  +X2 = List.drop(&2, U32, X, K)
  Gv.IBR(Y, X2, Equal.trans(Bool, Sp.is_bytes(BL.app(Y, X2)), Sp.is_bytes(X), True{}, Equal.cong(List<&2, U32>, Bool, l => Sp.is_bytes(l), BL.app(Y, X2), X, Gh4.TD(X, K)), hb))

# Exported: the phase at the cut is valid ...
def SQ.k6(+X: List<&2, U32>, +K: Nat, +flg: U32, +h: Rr.Hp, +hvh: {Gs.hv(flg, h) == True{} : Bool}) -> {Gs.hv(flg, Gv.hkh(List.take(&2, U32, X, K), flg, h)) == True{} : Bool}:
  Gw.HVK(List.take(&2, U32, X, K), flg, h, hvh)

# ... and the CRC16's check, carried on from the cut, flags nothing
def SQ.k7(+X: List<&2, U32>, +K: Nat, +flg: U32, +h: Rr.Hp, +crc: U32, +cnt: U32, +hok: {U32.is_eq(Gw.hbad(Gs.hcs(X, flg, h, (crc, cnt))), 0) == True{} : Bool}) -> {U32.is_eq(Gw.hbad(Gs.hcs(List.drop(&2, U32, X, K), flg, Gv.hkh(List.take(&2, U32, X, K), flg, h), (Gw.hc1(Gs.hcs(List.take(&2, U32, X, K), flg, h, (crc, cnt))), Gw.hbad(Gs.hcs(List.take(&2, U32, X, K), flg, h, (crc, cnt)))))), 0) == True{} : Bool}:
  -B = Bool
  -T = U32 & U32
  +Y = List.take(&2, U32, X, K)
  +X2 = List.drop(&2, U32, X, K)
  +h1 = Gv.hkh(Y, flg, h)
  Equal.trans(B, U32.is_eq(Gw.hbad(Gs.hcs(X2, flg, h1, (Gw.hc1(Gs.hcs(Y, flg, h, (crc, cnt))), Gw.hbad(Gs.hcs(Y, flg, h, (crc, cnt)))))), 0), U32.is_eq(Gw.hbad(Gs.hcs(X2, flg, h1, Gs.hcs(Y, flg, h, (crc, cnt)))), 0), True{},
    Equal.cong(T, B, v => U32.is_eq(Gw.hbad(Gs.hcs(X2, flg, h1, v)), 0), (Gw.hc1(Gs.hcs(Y, flg, h, (crc, cnt))), Gw.hbad(Gs.hcs(Y, flg, h, (crc, cnt)))), Gs.hcs(Y, flg, h, (crc, cnt)), Gw.PE(Gs.hcs(Y, flg, h, (crc, cnt)))),
    Equal.trans(B, U32.is_eq(Gw.hbad(Gs.hcs(X2, flg, h1, Gs.hcs(Y, flg, h, (crc, cnt)))), 0), U32.is_eq(Gw.hbad(Gs.hcs(BL.app(Y, X2), flg, h, (crc, cnt))), 0), True{},
      Equal.cong(T, B, v => U32.is_eq(Gw.hbad(v), 0), Gs.hcs(X2, flg, h1, Gs.hcs(Y, flg, h, (crc, cnt))), Gs.hcs(BL.app(Y, X2), flg, h, (crc, cnt)), Equal.sym(T, Gs.hcs(BL.app(Y, X2), flg, h, (crc, cnt)), Gs.hcs(X2, flg, h1, Gs.hcs(Y, flg, h, (crc, cnt))), Gw.HAPP(Y, X2, flg, h, (crc, cnt)))),
      Equal.trans(B, U32.is_eq(Gw.hbad(Gs.hcs(BL.app(Y, X2), flg, h, (crc, cnt))), 0), U32.is_eq(Gw.hbad(Gs.hcs(X, flg, h, (crc, cnt))), 0), True{},
        Equal.cong(List<&2, U32>, B, l => U32.is_eq(Gw.hbad(Gs.hcs(l, flg, h, (crc, cnt))), 0), BL.app(Y, X2), X, Equal.sym(List<&2, U32>, X, BL.app(Y, X2), XS(X, K))), hok)))

# Exported: the scan stopped at the window's end, N
def SQ.k5(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hW: {Nat.is_lt(Nat.add(N, 15n), Lk.Bd(d)) == True{} : Bool}, +P: Nat, +p: U32, +hp: {U32.to_nat(p) == P : Nat}, +hPN: {Nat.is_lt(N, P) == False{} : Bool}, +X: List<&2, U32>, +hcut: {Nat.is_lt(N, Nat.add(P, Pk.lenn(X))) == True{} : Bool}) -> {U32.to_nat(Lk.posn(List.take(&2, U32, X, Nat.sub(N, P)), p)) == N : Nat}:
  +K = Nat.sub(N, P)
  +Y = List.take(&2, U32, X, K)
  +hXK = Nt.le.nlt(K, Pk.lenn(X), Nt.lt.le1(K, Pk.lenn(X), KXL(P, N, X, hPN, hcut)))
  +eY = Wp.tlen(X, K, hXK)
  Equal.trans(Nat, U32.to_nat(Lk.posn(Y, p)), Nat.add(P, Pk.lenn(Y)), N, QV(d, hd, h2, z, I, N, n, hn, hzI, hW, P, p, hp, hPN, Y, Nt.le.nlt(Nat.add(P, Pk.lenn(Y)), N, Nt.le.rw(Nat.add(P, Pk.lenn(Y)), N, N, Equal.trans(Nat, Nat.add(P, Pk.lenn(Y)), Nat.add(P, K), N, Equal.cong(Nat, Nat, v => Nat.add(P, v), Pk.lenn(Y), K, eY), DM.add_sub(P, N, hPN)), Nt.le.refl(N)))),
    Equal.trans(Nat, Nat.add(P, Pk.lenn(Y)), Nat.add(P, K), N, Equal.cong(Nat, Nat, v => Nat.add(P, v), Pk.lenn(Y), K, eY), DM.add_sub(P, N, hPN)))

# Exported: the window does not reach the input's end at a cut
def SQ.e(+z: List<&2, U32>, +I: Nat, +N: Nat, +P: Nat, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hPN: {Nat.is_lt(N, P) == False{} : Bool}, +X: List<&2, U32>, +R: List<&2, U32>, +hY: {List.drop(&2, U32, z, Nat.add(I, P)) == BL.app(X, R) : List<&2, U32>}, +hcut: {Nat.is_lt(N, Nat.add(P, Pk.lenn(X))) == True{} : Bool}) -> {Nat.is_lt(Nat.add(I, N), Pk.lenn(z)) == True{} : Bool}:
  +K = Nat.sub(N, P)
  +IP = Nat.add(I, P)
  +D = Nat.sub(Pk.lenn(z), IP)
  +hzP = Nt.le.nlt(IP, Pk.lenn(z), Nt.le.trans(IP, Nat.add(I, N), Pk.lenn(z), Nt.add.le.r(I, P, N, Nt.nlt.le(P, N, hPN)), Nt.nlt.le(Nat.add(I, N), Pk.lenn(z), hzI)))
  +eD = Equal.trans(Nat, D, Pk.lenn(List.drop(&2, U32, z, IP)), Nat.add(Pk.lenn(X), Pk.lenn(R)), Equal.sym(Nat, Pk.lenn(List.drop(&2, U32, z, IP)), D, Wp.dlen(z, IP)),
    Equal.trans(Nat, Pk.lenn(List.drop(&2, U32, z, IP)), Pk.lenn(BL.app(X, R)), Nat.add(Pk.lenn(X), Pk.lenn(R)), Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), List.drop(&2, U32, z, IP), BL.app(X, R), hY), Lk.lenn.app(X, R)))
  +hKD = Nt.lt.le(Pk.lenn(X), K, D, KXL(P, N, X, hPN, hcut), Nt.le.rwb(Pk.lenn(X), Nat.add(Pk.lenn(X), Pk.lenn(R)), D, Equal.sym(Nat, D, Nat.add(Pk.lenn(X), Pk.lenn(R)), eD), Nt.le.addr(Pk.lenn(X), Pk.lenn(R))))
  +eK = DM.add_sub(P, N, hPN)
  +eIN = Equal.trans(Nat, Nat.add(I, N), Nat.add(I, Nat.add(P, K)), Nat.add(IP, K), Equal.cong(Nat, Nat, v => Nat.add(I, v), N, Nat.add(P, K), Equal.sym(Nat, Nat.add(P, K), N, eK)), Equal.sym(Nat, Nat.add(IP, K), Nat.add(I, Nat.add(P, K)), Arr.C4.Nat.add_assoc(I, P, K)))
  Wf.RWL(Nat.add(I, N), Nat.add(IP, K), Pk.lenn(z), True{}, eIN, Wf.RWR(Nat.add(IP, K), Pk.lenn(z), Nat.add(IP, D), True{}, Equal.sym(Nat, Nat.add(IP, D), Pk.lenn(z), DM.add_sub(IP, Pk.lenn(z), hzP)), Nt.lt.addl(IP, K, D, hKD)))

# Exported: SQ.k7 for either value of the check
def SQ.k7v(+X: List<&2, U32>, +K: Nat, +flg: U32, +h: Rr.Hp, +crc: U32, +cnt: U32, +v: Bool, +hok: {U32.is_eq(Gw.hbad(Gs.hcs(X, flg, h, (crc, cnt))), 0) == v : Bool}) -> {U32.is_eq(Gw.hbad(Gs.hcs(List.drop(&2, U32, X, K), flg, Gv.hkh(List.take(&2, U32, X, K), flg, h), (Gw.hc1(Gs.hcs(List.take(&2, U32, X, K), flg, h, (crc, cnt))), Gw.hbad(Gs.hcs(List.take(&2, U32, X, K), flg, h, (crc, cnt)))))), 0) == v : Bool}:
  -B = Bool
  -T = U32 & U32
  +Y = List.take(&2, U32, X, K)
  +X2 = List.drop(&2, U32, X, K)
  +h1 = Gv.hkh(Y, flg, h)
  Equal.trans(B, U32.is_eq(Gw.hbad(Gs.hcs(X2, flg, h1, (Gw.hc1(Gs.hcs(Y, flg, h, (crc, cnt))), Gw.hbad(Gs.hcs(Y, flg, h, (crc, cnt)))))), 0), U32.is_eq(Gw.hbad(Gs.hcs(X2, flg, h1, Gs.hcs(Y, flg, h, (crc, cnt)))), 0), v,
    Equal.cong(T, B, v => U32.is_eq(Gw.hbad(Gs.hcs(X2, flg, h1, v)), 0), (Gw.hc1(Gs.hcs(Y, flg, h, (crc, cnt))), Gw.hbad(Gs.hcs(Y, flg, h, (crc, cnt)))), Gs.hcs(Y, flg, h, (crc, cnt)), Gw.PE(Gs.hcs(Y, flg, h, (crc, cnt)))),
    Equal.trans(B, U32.is_eq(Gw.hbad(Gs.hcs(X2, flg, h1, Gs.hcs(Y, flg, h, (crc, cnt)))), 0), U32.is_eq(Gw.hbad(Gs.hcs(BL.app(Y, X2), flg, h, (crc, cnt))), 0), v,
      Equal.cong(T, B, v => U32.is_eq(Gw.hbad(v), 0), Gs.hcs(X2, flg, h1, Gs.hcs(Y, flg, h, (crc, cnt))), Gs.hcs(BL.app(Y, X2), flg, h, (crc, cnt)), Equal.sym(T, Gs.hcs(BL.app(Y, X2), flg, h, (crc, cnt)), Gs.hcs(X2, flg, h1, Gs.hcs(Y, flg, h, (crc, cnt))), Gw.HAPP(Y, X2, flg, h, (crc, cnt)))),
      Equal.trans(B, U32.is_eq(Gw.hbad(Gs.hcs(BL.app(Y, X2), flg, h, (crc, cnt))), 0), U32.is_eq(Gw.hbad(Gs.hcs(X, flg, h, (crc, cnt))), 0), v,
        Equal.cong(List<&2, U32>, B, l => U32.is_eq(Gw.hbad(Gs.hcs(l, flg, h, (crc, cnt))), 0), BL.app(Y, X2), X, Equal.sym(List<&2, U32>, X, BL.app(Y, X2), XS(X, K))), hok)))

# sc_hc at the header's end with the CRC16 flagged bad: RBadData there
def SBK(-A: Array<U32>, r: U32 & U32, +hb: {U32.is_eq(Gw.hbad(r), 0) == False{} : Bool}, -out: Array<U32>, +q: U32, +pos: U32, +n: U32, +flg: U32, +total: U32, +eof: Bool) -> {Rr.sc_hc(Gt.hcz(A, r), out, q, Rr.HEnd{}, pos, n, flg, total, eof) == Rr.Rd{Rr.at_byte(A, q, n, out, pos), 0, 0, total, pos, Rr.AScan{flg, Rr.HEnd{}}, eof, Rr.RBadData{}} : Rr.Rd}:
  match r:
    case (+c, +b):
      Equal.cong(Bool, Rr.Rd, x => Rr.sc_at(False{}, x, A, out, q, pos, n, flg, Rr.HEnd{}, c, b, total, eof), U32.is_eq(b, 0), False{}, hb)

# Exported: SQ.w for a header whose CRC16 the scan flags bad (law
# source_rejected's BadHcrc): RBadData at its end
def SQ.wb(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hW: {Nat.is_lt(Nat.add(N, 15n), Lk.Bd(d)) == True{} : Bool}, +P: Nat, +p: U32, +hp: {U32.to_nat(p) == P : Nat}, +hPN: {Nat.is_lt(N, P) == False{} : Bool}, +flg: U32, +h: Rr.Hp, +crc: U32, +cnt: U32, +X: List<&2, U32>, +R: List<&2, U32>, +hY: {List.drop(&2, U32, z, Nat.add(I, P)) == BL.app(X, R) : List<&2, U32>}, +hg: {Gv.gor(X, flg, h, Rr.hs_open(h)) == True{} : Bool}, +hb: {Sp.is_bytes(X) == True{} : Bool}, +he: {Gv.hkh(X, flg, h) == Rr.HEnd{} : Rr.Hp}, +hvh: {Gs.hv(flg, h) == True{} : Bool}, +hbd: {U32.is_eq(Gw.hbad(Gs.hcs(X, flg, h, (crc, cnt))), 0) == False{} : Bool}, -out: Array<U32>, +pos: U32, +total: U32, +eof: Bool, +hX: {Nat.is_lt(N, Nat.add(P, Pk.lenn(X))) == False{} : Bool}) -> {Rr.st_scan(Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, out, pos), flg, h, crc, cnt, total, eof) == Rr.Rd{Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), Lk.posn(X, p), n, out, pos), 0, 0, total, pos, Rr.AScan{flg, Rr.HEnd{}}, eof, Rr.RBadData{}} : Rr.Rd}:
  +K = Nat.sub(N, P)
  +LX = Pk.lenn(X)
  +eK = DM.add_sub(P, N, hPN)
  +hKX = CNL(P, K, LX, Wf.RWL(Nat.add(P, K), N, Nat.add(P, LX), False{}, eK, hX))
  +j = Nat.sub(K, LX)
  +eKj = DM.add_sub(LX, K, hKX)
  +eT = Equal.trans(List<&2, U32>, List.take(&2, U32, BL.app(X, R), K), List.take(&2, U32, BL.app(X, R), Nat.add(LX, j)), BL.app(X, List.take(&2, U32, R, j)),
    Equal.cong(Nat, List<&2, U32>, k => List.take(&2, U32, BL.app(X, R), k), K, Nat.add(LX, j), Equal.sym(Nat, Nat.add(LX, j), K, eKj)), Gh.TKA(X, R, j))
  +WP = Gj.WP(z, I, P)
  +hz = Equal.trans(List<&2, U32>, Gj.ZW(z, I, N), BL.app(WP, List.take(&2, U32, BL.app(X, R), K)), BL.app(WP, BL.app(X, List.take(&2, U32, R, j))),
    WS(z, I, N, P, hzI, hPN, X, R, hY), Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(WP, l), List.take(&2, U32, BL.app(X, R), K), BL.app(X, List.take(&2, U32, R, j)), eT))
  +hL = Gh.L15(Pk.lenn(Gj.ZW(z, I, N)), Lk.Bd(d), Gl.HL15(d, hd, h2, z, I, N, n, hn, hzI, hW, P, p, hp, hPN))
  -A = H2.AZ(d, Gj.ZW(z, I, N))
  +q = Lk.posn(X, p)
  +R2 = List.take(&2, U32, R, j)
  +hwp = Gl.HW(d, hd, h2, z, I, N, n, hn, hzI, hW, P, p, hp, hPN)
  Equal.trans(Rr.Rd, Rr.st_scan(Rr.at_byte(A, p, n, out, pos), flg, h, crc, cnt, total, eof), Rr.sc_end(Gv.hzw(A, (q, Rr.HEnd{})), out, p, h, crc, cnt, pos, n, flg, total, eof), Rr.Rd{Rr.at_byte(A, q, n, out, pos), 0, 0, total, pos, Rr.AScan{flg, Rr.HEnd{}}, eof, Rr.RBadData{}},
    Gv.SC.w(d, hd, h2, Gj.ZW(z, I, N), hL, n, Gl.HN(d, hd, h2, z, I, N, n, hn, hzI, hW, P, p, hp, hPN), WP, X, R2, hz, p, hwp, out, pos, flg, h, crc, cnt, total, eof, hg, hb, he),
    Equal.trans(Rr.Rd, Rr.sc_end(Gv.hzw(A, (q, Rr.HEnd{})), out, p, h, crc, cnt, pos, n, flg, total, eof), Rr.sc_hc(Gt.hcz(A, Gs.hcs(X, flg, h, (crc, cnt))), out, q, Rr.HEnd{}, pos, n, flg, total, eof), Rr.Rd{Rr.at_byte(A, q, n, out, pos), 0, 0, total, pos, Rr.AScan{flg, Rr.HEnd{}}, eof, Rr.RBadData{}},
      Gt.SE.w(d, hd, h2, Gj.ZW(z, I, N), hL, WP, X, R2, hz, p, hwp, hb, out, pos, n, flg, h, crc, cnt, total, eof, hg, hvh, he),
      SBK(A, Gs.hcs(X, flg, h, (crc, cnt)), hbd, out, q, pos, n, flg, total, eof)))
