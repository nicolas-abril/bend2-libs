# gzip-frame soundness, the header scanner across input windows
# (PROOF-PLAN S6, xgs 7; hand-written). The input window holds z's N bytes
# from I (gsj's ZW packed at depth d, as gsq); the reader stands at its byte
# P inside a member's header that started at S: z from S is Xs, the bytes
# the scanner read so far (from HFix{10}: it went on through them, h is
# their phase, (crc, cnt) their ghs hcs), then z from I + P. The scan of
# the window's bytes from P (Y, gx7 HZB) read X:
# - SCX: st_scan there is sc_at for Xs ++ X: its phase, CRC and check;
# - SXR / SXD: z from I + P is X then z from I + P + |X|, so z from S is
#   Xs ++ X then that (the invariant at the scan's end);
# - SXG: the scan went on through Xs ++ X from HFix{10};
# - SXL / SXQ: the scan's end is P + |X| <= N, in the window (gsq QV);
# - SXN: a scan that read all of Y ends at the window's end N.
# Refills keep the input byte (gd0 FEQ), so the invariant crosses windows
# as it is.
import Base
import ../reader.bend as Rr
import ./gx7.bend as Gx7
import ./gsv.bend as Gv
import ./ghs.bend as Gs
import ./ghw.bend as Gw
import ./gch2.bend as H2
import ./gch4.bend as Gh4
import ./gsh.bend as Gh
import ./gsj.bend as Gj
import ./gsl.bend as Gl
import ./gsq.bend as Gq
import ./gx1.bend as Gx1
import ../../deflate/SPEC.bend as Sp
import ../../deflate/proof/wput.bend as Wp
import ../../byte-words/lists.bend as BL
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/array.bend as Arr

# the window's bytes from P
def wy(+z: List<&2, U32>, +I: Nat, +N: Nat, +P: Nat) -> List<&2, U32>:
  List.take(&2, U32, List.drop(&2, U32, z, Nat.add(I, P)), Nat.sub(N, P))

# Exported: they are bytes
def WYB(+z: List<&2, U32>, +isb: {Sp.is_bytes(z) == True{} : Bool}, +I: Nat, +N: Nat, +P: Nat) -> {Sp.is_bytes(wy(z, I, N, P)) == True{} : Bool}:
  Gh.BYT(List.drop(&2, U32, z, Nat.add(I, P)), Nat.sub(N, P), Gx1.BDR(z, Nat.add(I, P), isb))

# Exported: z from I + P is X then z from I + P + |X|, when the window's
# bytes from P are X then R
def SXR(+z: List<&2, U32>, +I: Nat, +N: Nat, +P: Nat, +X: List<&2, U32>, +R: List<&2, U32>, +hY: {wy(z, I, N, P) == BL.app(X, R) : List<&2, U32>}) -> {List.drop(&2, U32, z, Nat.add(I, P)) == BL.app(X, List.drop(&2, U32, z, Nat.add(Nat.add(I, P), Pk.lenn(X)))) : List<&2, U32>}:
  +D = List.drop(&2, U32, z, Nat.add(I, P))
  +K = Nat.sub(N, P)
  +T = BL.app(R, List.drop(&2, U32, D, K))
  +e1 = Equal.trans(List<&2, U32>, D, BL.app(List.take(&2, U32, D, K), List.drop(&2, U32, D, K)), BL.app(BL.app(X, R), List.drop(&2, U32, D, K)),
    Equal.sym(List<&2, U32>, BL.app(List.take(&2, U32, D, K), List.drop(&2, U32, D, K)), D, Gh4.TD(D, K)),
    Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(l, List.drop(&2, U32, D, K)), List.take(&2, U32, D, K), BL.app(X, R), hY))
  +eD = Equal.trans(List<&2, U32>, D, BL.app(BL.app(X, R), List.drop(&2, U32, D, K)), BL.app(X, T), e1, Lk.app.assoc(X, R, List.drop(&2, U32, D, K)))
  +eT = Equal.trans(List<&2, U32>, List.drop(&2, U32, D, Pk.lenn(X)), List.drop(&2, U32, BL.app(X, T), Pk.lenn(X)), T,
    Equal.cong(List<&2, U32>, List<&2, U32>, l => List.drop(&2, U32, l, Pk.lenn(X)), D, BL.app(X, T), eD), Gq.DA(X, T))
  +eZ = Equal.trans(List<&2, U32>, T, List.drop(&2, U32, D, Pk.lenn(X)), List.drop(&2, U32, z, Nat.add(Nat.add(I, P), Pk.lenn(X))),
    Equal.sym(List<&2, U32>, List.drop(&2, U32, D, Pk.lenn(X)), T, eT), Wp.ddrop(z, Nat.add(I, P), Pk.lenn(X)))
  Equal.trans(List<&2, U32>, D, BL.app(X, T), BL.app(X, List.drop(&2, U32, z, Nat.add(Nat.add(I, P), Pk.lenn(X)))), eD,
    Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(X, l), T, List.drop(&2, U32, z, Nat.add(Nat.add(I, P), Pk.lenn(X))), eZ))

# Exported: z from S is Xs ++ X, then z from I + P + |X|
def SXD(+z: List<&2, U32>, +S: Nat, +Xs: List<&2, U32>, +I: Nat, +N: Nat, +P: Nat, +hS: {List.drop(&2, U32, z, S) == BL.app(Xs, List.drop(&2, U32, z, Nat.add(I, P))) : List<&2, U32>}, +X: List<&2, U32>, +R: List<&2, U32>, +hY: {wy(z, I, N, P) == BL.app(X, R) : List<&2, U32>}) -> {List.drop(&2, U32, z, S) == BL.app(BL.app(Xs, X), List.drop(&2, U32, z, Nat.add(Nat.add(I, P), Pk.lenn(X)))) : List<&2, U32>}:
  +T = List.drop(&2, U32, z, Nat.add(Nat.add(I, P), Pk.lenn(X)))
  Equal.trans(List<&2, U32>, List.drop(&2, U32, z, S), BL.app(Xs, List.drop(&2, U32, z, Nat.add(I, P))), BL.app(BL.app(Xs, X), T), hS,
    Equal.trans(List<&2, U32>, BL.app(Xs, List.drop(&2, U32, z, Nat.add(I, P))), BL.app(Xs, BL.app(X, T)), BL.app(BL.app(Xs, X), T),
      Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(Xs, l), List.drop(&2, U32, z, Nat.add(I, P)), BL.app(X, T), SXR(z, I, N, P, X, R, hY)),
      Equal.sym(List<&2, U32>, BL.app(BL.app(Xs, X), T), BL.app(Xs, BL.app(X, T)), Lk.app.assoc(Xs, X, T))))

# Exported: the scan went on through Xs ++ X from HFix{10}
def SXG(+Xs: List<&2, U32>, +X: List<&2, U32>, +flg: U32, +h: Rr.Hp, +hh: {h == Gv.hkh(Xs, flg, Rr.HFix{10}) : Rr.Hp}, +hgs: {Gv.gor(Xs, flg, Rr.HFix{10}, True{}) == True{} : Bool}, +hg: {Gv.gor(X, flg, h, Rr.hs_open(h)) == True{} : Bool}) -> {Gv.gor(BL.app(Xs, X), flg, Rr.HFix{10}, True{}) == True{} : Bool}:
  +H = Gv.hkh(Xs, flg, Rr.HFix{10})
  +A = Gv.gor(Xs, flg, Rr.HFix{10}, True{})
  +B = Gv.gor(X, flg, H, Gv.gof(Xs, flg, Rr.HFix{10}, True{}))
  +eB = Equal.trans(Bool, B, Gv.gor(X, flg, H, Rr.hs_open(H)), True{},
    Equal.cong(Bool, Bool, v => Gv.gor(X, flg, H, v), Gv.gof(Xs, flg, Rr.HFix{10}, True{}), Rr.hs_open(H), Gv.GOF(Xs, flg, Rr.HFix{10})),
    Equal.trans(Bool, Gv.gor(X, flg, H, Rr.hs_open(H)), Gv.gor(X, flg, h, Rr.hs_open(h)), True{},
      Equal.cong(Rr.Hp, Bool, v => Gv.gor(X, flg, v, Rr.hs_open(v)), H, h, Equal.sym(Rr.Hp, h, H, hh)), hg))
  Equal.trans(Bool, Gv.gor(BL.app(Xs, X), flg, Rr.HFix{10}, True{}), Bool.and(A, B), True{}, Gv.GORA(Xs, X, flg, Rr.HFix{10}, True{}),
    Equal.trans(Bool, Bool.and(A, B), Bool.and(True{}, B), True{}, Equal.cong(Bool, Bool, v => Bool.and(v, B), A, True{}, hgs), eB))

# Exported: the scan's bytes fit the window: N >= P + |X|
def SXL(+z: List<&2, U32>, +I: Nat, +N: Nat, +P: Nat, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hPN: {Nat.is_lt(N, P) == False{} : Bool}, +X: List<&2, U32>, +R: List<&2, U32>, +hY: {wy(z, I, N, P) == BL.app(X, R) : List<&2, U32>}) -> {Nat.is_lt(N, Nat.add(P, Pk.lenn(X))) == False{} : Bool}:
  +W = Gj.WP(z, I, P)
  +hz = Equal.trans(List<&2, U32>, Gj.ZW(z, I, N), BL.app(W, wy(z, I, N, P)), BL.app(W, BL.app(X, R)), Gj.WSP(z, I, N, P, hzI, hPN), Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(W, l), wy(z, I, N, P), BL.app(X, R), hY))
  +eN = Equal.trans(Nat, N, Pk.lenn(Gj.ZW(z, I, N)), Pk.lenn(BL.app(W, BL.app(X, R))), Equal.sym(Nat, Pk.lenn(Gj.ZW(z, I, N)), N, Gj.ZWL(z, I, N, hzI)), Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), Gj.ZW(z, I, N), BL.app(W, BL.app(X, R)), hz))
  +eL = Equal.trans(Nat, Pk.lenn(BL.app(W, BL.app(X, R))), Nat.add(Pk.lenn(W), Pk.lenn(BL.app(X, R))), Nat.add(P, Nat.add(Pk.lenn(X), Pk.lenn(R))), Lk.lenn.app(W, BL.app(X, R)),
    Equal.trans(Nat, Nat.add(Pk.lenn(W), Pk.lenn(BL.app(X, R))), Nat.add(P, Pk.lenn(BL.app(X, R))), Nat.add(P, Nat.add(Pk.lenn(X), Pk.lenn(R))),
      Equal.cong(Nat, Nat, v => Nat.add(v, Pk.lenn(BL.app(X, R))), Pk.lenn(W), P, Gj.WPL(z, I, N, P, hzI, hPN)),
      Equal.cong(Nat, Nat, v => Nat.add(P, v), Pk.lenn(BL.app(X, R)), Nat.add(Pk.lenn(X), Pk.lenn(R)), Lk.lenn.app(X, R))))
  +eA = Equal.trans(Nat, N, Pk.lenn(BL.app(W, BL.app(X, R))), Nat.add(Nat.add(P, Pk.lenn(X)), Pk.lenn(R)), eN,
    Equal.trans(Nat, Pk.lenn(BL.app(W, BL.app(X, R))), Nat.add(P, Nat.add(Pk.lenn(X), Pk.lenn(R))), Nat.add(Nat.add(P, Pk.lenn(X)), Pk.lenn(R)), eL, Equal.sym(Nat, Nat.add(Nat.add(P, Pk.lenn(X)), Pk.lenn(R)), Nat.add(P, Nat.add(Pk.lenn(X), Pk.lenn(R))), Arr.C4.Nat.add_assoc(P, Pk.lenn(X), Pk.lenn(R)))))
  +hA = Nt.le.nlt(Nat.add(P, Pk.lenn(X)), Nat.add(Nat.add(P, Pk.lenn(X)), Pk.lenn(R)), Nt.le.addr(Nat.add(P, Pk.lenn(X)), Pk.lenn(R)))
  Equal.trans(Bool, Nat.is_lt(N, Nat.add(P, Pk.lenn(X))), Nat.is_lt(Nat.add(Nat.add(P, Pk.lenn(X)), Pk.lenn(R)), Nat.add(P, Pk.lenn(X))), False{},
    Equal.cong(Nat, Bool, v => Nat.is_lt(v, Nat.add(P, Pk.lenn(X))), N, Nat.add(Nat.add(P, Pk.lenn(X)), Pk.lenn(R)), eA), hA)

# Exported: a scan that read all of the window's bytes from P ends at N
def SXN(+z: List<&2, U32>, +I: Nat, +N: Nat, +P: Nat, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hPN: {Nat.is_lt(N, P) == False{} : Bool}, +X: List<&2, U32>, +hY: {wy(z, I, N, P) == X : List<&2, U32>}) -> {Nat.add(P, Pk.lenn(X)) == N : Nat}:
  +W = Gj.WP(z, I, P)
  +hz = Equal.trans(List<&2, U32>, Gj.ZW(z, I, N), BL.app(W, wy(z, I, N, P)), BL.app(W, X), Gj.WSP(z, I, N, P, hzI, hPN), Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(W, l), wy(z, I, N, P), X, hY))
  +eN = Equal.trans(Nat, N, Pk.lenn(Gj.ZW(z, I, N)), Pk.lenn(BL.app(W, X)), Equal.sym(Nat, Pk.lenn(Gj.ZW(z, I, N)), N, Gj.ZWL(z, I, N, hzI)), Equal.cong(List<&2, U32>, Nat, l => Pk.lenn(l), Gj.ZW(z, I, N), BL.app(W, X), hz))
  +eL = Equal.trans(Nat, Pk.lenn(BL.app(W, X)), Nat.add(Pk.lenn(W), Pk.lenn(X)), Nat.add(P, Pk.lenn(X)), Lk.lenn.app(W, X), Equal.cong(Nat, Nat, v => Nat.add(v, Pk.lenn(X)), Pk.lenn(W), P, Gj.WPL(z, I, N, P, hzI, hPN)))
  Equal.sym(Nat, N, Nat.add(P, Pk.lenn(X)), Equal.trans(Nat, N, Pk.lenn(BL.app(W, X)), Nat.add(P, Pk.lenn(X)), eN, eL))

# Exported: the scan's end in the window is P + |X|
def SXQ(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hW: {Nat.is_lt(Nat.add(N, 15n), Lk.Bd(d)) == True{} : Bool}, +P: Nat, +p: U32, +hp: {U32.to_nat(p) == P : Nat}, +hPN: {Nat.is_lt(N, P) == False{} : Bool}, +X: List<&2, U32>, +R: List<&2, U32>, +hY: {wy(z, I, N, P) == BL.app(X, R) : List<&2, U32>}) -> {U32.to_nat(Lk.posn(X, p)) == Nat.add(P, Pk.lenn(X)) : Nat}:
  Gq.QV(d, hd, h2, z, I, N, n, hn, hzI, hW, P, p, hp, hPN, X, SXL(z, I, N, P, hzI, hPN, X, R, hY))

# Exported: st_scan at P, after the header's bytes Xs (its phase h and
# CRC and check (crc, cnt) theirs), whose scan of the window read X: sc_at
# for Xs ++ X
def SCX(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +isb: {Sp.is_bytes(z) == True{} : Bool}, +I: Nat, +N: Nat, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hW: {Nat.is_lt(Nat.add(N, 15n), Lk.Bd(d)) == True{} : Bool}, +P: Nat, +p: U32, +hp: {U32.to_nat(p) == P : Nat}, +hPN: {Nat.is_lt(N, P) == False{} : Bool}, +X: List<&2, U32>, +R: List<&2, U32>, +hY: {wy(z, I, N, P) == BL.app(X, R) : List<&2, U32>}, -out: Array<U32>, +pos: U32, +flg: U32, +h: Rr.Hp, +crc: U32, +cnt: U32, +total: U32, +eof: Bool, +Xs: List<&2, U32>, +hh: {h == Gv.hkh(Xs, flg, Rr.HFix{10}) : Rr.Hp}, +hr: {(crc, cnt) == Gs.hcs(Xs, flg, Rr.HFix{10}, (0, 0)) : U32 & U32}, +hvh: {Gs.hv(flg, h) == True{} : Bool}, +hg: {Gv.gor(X, flg, h, Rr.hs_open(h)) == True{} : Bool}, +hq: {Gv.hzq(BL.app(X, R), flg, h, Rr.hs_open(h), p) == (Lk.posn(X, p), Gv.hkh(X, flg, h)) : U32 & Rr.Hp})
    -> {Rr.st_scan(Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, out, pos), flg, h, crc, cnt, total, eof) == Rr.sc_at(Rr.hs_open(Gv.hkh(BL.app(Xs, X), flg, Rr.HFix{10})), U32.is_eq(Gw.hbad(Gs.hcs(BL.app(Xs, X), flg, Rr.HFix{10}, (0, 0))), 0), H2.AZ(d, Gj.ZW(z, I, N)), out, Lk.posn(X, p), pos, n, flg, Gv.hkh(BL.app(Xs, X), flg, Rr.HFix{10}), Gw.hc1(Gs.hcs(BL.app(Xs, X), flg, Rr.HFix{10}, (0, 0))), Gw.hbad(Gs.hcs(BL.app(Xs, X), flg, Rr.HFix{10}, (0, 0))), total, eof) : Rr.Rd}:
  -A = H2.AZ(d, Gj.ZW(z, I, N))
  +W = Gj.WP(z, I, P)
  +q = Lk.posn(X, p)
  +H = Gv.hkh(Xs, flg, Rr.HFix{10})
  -C = Gs.hcs(Xs, flg, Rr.HFix{10}, (0, 0))
  +hz = Equal.trans(List<&2, U32>, Gj.ZW(z, I, N), BL.app(W, wy(z, I, N, P)), BL.app(W, BL.app(X, R)), Gj.WSP(z, I, N, P, hzI, hPN), Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(W, l), wy(z, I, N, P), BL.app(X, R), hY))
  +hL = Gh.L15(Pk.lenn(Gj.ZW(z, I, N)), Lk.Bd(d), Gl.HL15(d, hd, h2, z, I, N, n, hn, hzI, hW, P, p, hp, hPN))
  +hbY = Equal.trans(Bool, Sp.is_bytes(BL.app(X, R)), Sp.is_bytes(wy(z, I, N, P)), True{}, Equal.cong(List<&2, U32>, Bool, l => Sp.is_bytes(l), BL.app(X, R), wy(z, I, N, P), Equal.sym(List<&2, U32>, wy(z, I, N, P), BL.app(X, R), hY)), WYB(z, isb, I, N, P))
  +hby = Gv.IBL(X, R, hbY)
  +e1 = Gx7.SCE(d, hd, h2, Gj.ZW(z, I, N), hL, n, Gl.HN(d, hd, h2, z, I, N, n, hn, hzI, hW, P, p, hp, hPN), W, X, R, hz, p, Gl.HW(d, hd, h2, z, I, N, n, hn, hzI, hW, P, p, hp, hPN), out, pos, flg, h, crc, cnt, total, eof, hby, hg, hq, hvh)
  -F1 = Rr.sc_at(Rr.hs_open(Gv.hkh(X, flg, h)), U32.is_eq(Gw.hbad(Gs.hcs(X, flg, h, (crc, cnt))), 0), A, out, q, pos, n, flg, Gv.hkh(X, flg, h), Gw.hc1(Gs.hcs(X, flg, h, (crc, cnt))), Gw.hbad(Gs.hcs(X, flg, h, (crc, cnt))), total, eof)
  -F2 = Rr.sc_at(Rr.hs_open(Gv.hkh(X, flg, H)), U32.is_eq(Gw.hbad(Gs.hcs(X, flg, H, (crc, cnt))), 0), A, out, q, pos, n, flg, Gv.hkh(X, flg, H), Gw.hc1(Gs.hcs(X, flg, H, (crc, cnt))), Gw.hbad(Gs.hcs(X, flg, H, (crc, cnt))), total, eof)
  -F3 = Rr.sc_at(Rr.hs_open(Gv.hkh(X, flg, H)), U32.is_eq(Gw.hbad(Gs.hcs(X, flg, H, C)), 0), A, out, q, pos, n, flg, Gv.hkh(X, flg, H), Gw.hc1(Gs.hcs(X, flg, H, C)), Gw.hbad(Gs.hcs(X, flg, H, C)), total, eof)
  -F4 = Rr.sc_at(Rr.hs_open(Gv.hkh(BL.app(Xs, X), flg, Rr.HFix{10})), U32.is_eq(Gw.hbad(Gs.hcs(X, flg, H, C)), 0), A, out, q, pos, n, flg, Gv.hkh(BL.app(Xs, X), flg, Rr.HFix{10}), Gw.hc1(Gs.hcs(X, flg, H, C)), Gw.hbad(Gs.hcs(X, flg, H, C)), total, eof)
  -F5 = Rr.sc_at(Rr.hs_open(Gv.hkh(BL.app(Xs, X), flg, Rr.HFix{10})), U32.is_eq(Gw.hbad(Gs.hcs(BL.app(Xs, X), flg, Rr.HFix{10}, (0, 0))), 0), A, out, q, pos, n, flg, Gv.hkh(BL.app(Xs, X), flg, Rr.HFix{10}), Gw.hc1(Gs.hcs(BL.app(Xs, X), flg, Rr.HFix{10}, (0, 0))), Gw.hbad(Gs.hcs(BL.app(Xs, X), flg, Rr.HFix{10}, (0, 0))), total, eof)
  +e2 = Equal.cong(Rr.Hp, Rr.Rd, v => Rr.sc_at(Rr.hs_open(Gv.hkh(X, flg, v)), U32.is_eq(Gw.hbad(Gs.hcs(X, flg, v, (crc, cnt))), 0), A, out, q, pos, n, flg, Gv.hkh(X, flg, v), Gw.hc1(Gs.hcs(X, flg, v, (crc, cnt))), Gw.hbad(Gs.hcs(X, flg, v, (crc, cnt))), total, eof), h, H, hh)
  +e3 = Equal.cong(U32 & U32, Rr.Rd, r => Rr.sc_at(Rr.hs_open(Gv.hkh(X, flg, H)), U32.is_eq(Gw.hbad(Gs.hcs(X, flg, H, r)), 0), A, out, q, pos, n, flg, Gv.hkh(X, flg, H), Gw.hc1(Gs.hcs(X, flg, H, r)), Gw.hbad(Gs.hcs(X, flg, H, r)), total, eof), (crc, cnt), C, hr)
  +e4 = Equal.cong(Rr.Hp, Rr.Rd, v => Rr.sc_at(Rr.hs_open(v), U32.is_eq(Gw.hbad(Gs.hcs(X, flg, H, C)), 0), A, out, q, pos, n, flg, v, Gw.hc1(Gs.hcs(X, flg, H, C)), Gw.hbad(Gs.hcs(X, flg, H, C)), total, eof), Gv.hkh(X, flg, H), Gv.hkh(BL.app(Xs, X), flg, Rr.HFix{10}), Equal.sym(Rr.Hp, Gv.hkh(BL.app(Xs, X), flg, Rr.HFix{10}), Gv.hkh(X, flg, H), Gv.HKHA(Xs, X, flg, Rr.HFix{10})))
  +e5 = Equal.cong(U32 & U32, Rr.Rd, r => Rr.sc_at(Rr.hs_open(Gv.hkh(BL.app(Xs, X), flg, Rr.HFix{10})), U32.is_eq(Gw.hbad(r), 0), A, out, q, pos, n, flg, Gv.hkh(BL.app(Xs, X), flg, Rr.HFix{10}), Gw.hc1(r), Gw.hbad(r), total, eof), Gs.hcs(X, flg, H, C), Gs.hcs(BL.app(Xs, X), flg, Rr.HFix{10}, (0, 0)), Equal.sym(U32 & U32, Gs.hcs(BL.app(Xs, X), flg, Rr.HFix{10}, (0, 0)), Gs.hcs(X, flg, H, C), Gw.HAPP(Xs, X, flg, Rr.HFix{10}, (0, 0))))
  Equal.trans(Rr.Rd, Rr.st_scan(Rr.at_byte(A, p, n, out, pos), flg, h, crc, cnt, total, eof), F1, F5, e1,
    Equal.trans(Rr.Rd, F1, F2, F5, e2,
      Equal.trans(Rr.Rd, F2, F3, F5, e3,
        Equal.trans(Rr.Rd, F3, F4, F5, e4, e5))))
