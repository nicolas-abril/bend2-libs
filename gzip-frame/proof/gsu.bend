# The header scanner's entry (laws source_complete / source_rejected;
# gralha-deflate's PROOF-PLAN.md, "Streaming"). A member whose header the
# fast path cannot take (gsl's HL.c / HL.w) goes to reader.bend's
# hd_scan, which reads FLG at the window's byte P + 3: HSE, the scanner
# starts at P in its first phase HFix{10}, with that FLG.
import Base
import ../reader.bend as Rr
import ./gch2.bend as H2
import ./gsh.bend as Gh
import ./gsj.bend as Gj
import ./gsl.bend as Gl
import ./gsq.bend as Gq
import ../../deflate/proof/wfill.bend as Wf
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/divmod.bend as DM
import ../../byte-words/lists.bend as BL
import ../../byte-words/words.bend as Words

# the 4 first bytes in the window: N - P >= 4
def HK4(+P: Nat, +N: Nat, +hPN: {Nat.is_lt(N, P) == False{} : Bool}, +h4: {Nat.is_lt(N, Nat.add(P, 4n)) == False{} : Bool}) -> {Nat.is_lt(Nat.sub(N, P), 4n) == False{} : Bool}:
  Gq.CNL(P, Nat.sub(N, P), 4n, Wf.RWL(Nat.add(P, Nat.sub(N, P)), N, Nat.add(P, 4n), False{}, DM.add_sub(P, N, hPN), h4))

# take of the 4 bytes' list at 4 + j
def TK4(+flg: U32, +Rest: List<&2, U32>, +j: Nat) -> {List.take(&2, U32, Con{31, Con{139, Con{8, Con{flg, Rest}}}}, Nat.add(4n, j)) == BL.app([31, 139, 8], Con{flg, List.take(&2, U32, Rest, j)}) : List<&2, U32>}:
  {==}

# the window is WP ++ [31, 139, 8] ++ FLG ++ ...
def HZ(+z: List<&2, U32>, +I: Nat, +N: Nat, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +P: Nat, +hPN: {Nat.is_lt(N, P) == False{} : Bool}, +flg: U32, +Rest: List<&2, U32>, +hY: {List.drop(&2, U32, z, Nat.add(I, P)) == Con{31, Con{139, Con{8, Con{flg, Rest}}}} : List<&2, U32>}, +h4: {Nat.is_lt(N, Nat.add(P, 4n)) == False{} : Bool})
    -> {Gj.ZW(z, I, N) == BL.app(BL.app(Gj.WP(z, I, P), [31, 139, 8]), Con{flg, List.take(&2, U32, Rest, Nat.sub(Nat.sub(N, P), 4n))}) : List<&2, U32>}:
  +WP = Gj.WP(z, I, P)
  +K = Nat.sub(N, P)
  +j = Nat.sub(K, 4n)
  +e1 = Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(WP, List.take(&2, U32, l, K)), List.drop(&2, U32, z, Nat.add(I, P)), Con{31, Con{139, Con{8, Con{flg, Rest}}}}, hY)
  +e2 = Equal.cong(Nat, List<&2, U32>, k => BL.app(WP, List.take(&2, U32, Con{31, Con{139, Con{8, Con{flg, Rest}}}}, k)), K, Nat.add(4n, j), Equal.sym(Nat, Nat.add(4n, j), K, DM.add_sub(4n, K, HK4(P, N, hPN, h4))))
  +e3 = Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(WP, l), List.take(&2, U32, Con{31, Con{139, Con{8, Con{flg, Rest}}}}, Nat.add(4n, j)), BL.app([31, 139, 8], Con{flg, List.take(&2, U32, Rest, j)}), TK4(flg, Rest, j))
  +e4 = Equal.sym(List<&2, U32>, BL.app(BL.app(WP, [31, 139, 8]), Con{flg, List.take(&2, U32, Rest, j)}), BL.app(WP, BL.app([31, 139, 8], Con{flg, List.take(&2, U32, Rest, j)})), Lk.app.assoc(WP, [31, 139, 8], Con{flg, List.take(&2, U32, Rest, j)}))
  Equal.trans(List<&2, U32>, Gj.ZW(z, I, N), BL.app(WP, List.take(&2, U32, List.drop(&2, U32, z, Nat.add(I, P)), K)), BL.app(BL.app(WP, [31, 139, 8]), Con{flg, List.take(&2, U32, Rest, j)}),
    Gj.WSP(z, I, N, P, hzI, hPN),
    Equal.trans(List<&2, U32>, BL.app(WP, List.take(&2, U32, List.drop(&2, U32, z, Nat.add(I, P)), K)), BL.app(WP, List.take(&2, U32, Con{31, Con{139, Con{8, Con{flg, Rest}}}}, K)), BL.app(BL.app(WP, [31, 139, 8]), Con{flg, List.take(&2, U32, Rest, j)}), e1,
      Equal.trans(List<&2, U32>, BL.app(WP, List.take(&2, U32, Con{31, Con{139, Con{8, Con{flg, Rest}}}}, K)), BL.app(WP, List.take(&2, U32, Con{31, Con{139, Con{8, Con{flg, Rest}}}}, Nat.add(4n, j))), BL.app(BL.app(WP, [31, 139, 8]), Con{flg, List.take(&2, U32, Rest, j)}), e2,
        Equal.trans(List<&2, U32>, BL.app(WP, List.take(&2, U32, Con{31, Con{139, Con{8, Con{flg, Rest}}}}, Nat.add(4n, j))), BL.app(WP, BL.app([31, 139, 8], Con{flg, List.take(&2, U32, Rest, j)})), BL.app(BL.app(WP, [31, 139, 8]), Con{flg, List.take(&2, U32, Rest, j)}), e3, e4))))

# P + 3 < 2^32
def H3N(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +N: Nat, +hW: {Nat.is_lt(Nat.add(N, 15n), Lk.Bd(d)) == True{} : Bool}, +P: Nat, +h4: {Nat.is_lt(N, Nat.add(P, 4n)) == False{} : Bool}) -> {Nat.is_lt(Nat.add(P, 3n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  +hNB = Nt.lelt(N, Nat.add(N, 15n), Lk.Bd(d), Nt.le.addr(N, 15n), hW)
  +hNU = Arr.BP.lt.trans(N, Lk.Bd(d), Arr.C4.Nat.up(32n, 1n), hNB, Lk.Bd.ltk(d, 32n, h2))
  +h3 = Nt.lt.le(Nat.add(P, 4n), Nat.add(P, 3n), N, Nt.lt.addl(P, 3n, 4n, {==}), Nt.nlt.le(Nat.add(P, 4n), N, h4))
  Nt.le.lt(Nat.add(P, 3n), N, Arr.C4.Nat.up(32n, 1n), Nt.lt.le1(Nat.add(P, 3n), N, h3), hNU)

# FLG's index p + 3 is |WP ++ [31, 139, 8]|
def HP3(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hW: {Nat.is_lt(Nat.add(N, 15n), Lk.Bd(d)) == True{} : Bool}, +P: Nat, +p: U32, +hp: {U32.to_nat(p) == P : Nat}, +hPN: {Nat.is_lt(N, P) == False{} : Bool}, +h4: {Nat.is_lt(N, Nat.add(P, 4n)) == False{} : Bool})
    -> {U32.to_nat((p + 3 : U32)) == Pk.lenn(BL.app(Gj.WP(z, I, P), [31, 139, 8])) : Nat}:
  +WP = Gj.WP(z, I, P)
  +eL = Equal.trans(Nat, Pk.lenn(BL.app(WP, [31, 139, 8])), Nat.add(Pk.lenn(WP), 3n), Nat.add(P, 3n), Lk.lenn.app(WP, [31, 139, 8]), Equal.cong(Nat, Nat, v => Nat.add(v, 3n), Pk.lenn(WP), P, Gj.WPL(z, I, N, P, hzI, hPN)))
  Equal.trans(Nat, U32.to_nat((p + 3 : U32)), Nat.add(P, 3n), Pk.lenn(BL.app(WP, [31, 139, 8])), Gh.UA(p, 3, P, 3n, hp, {==}, H3N(d, h2, N, hW, P, h4)), Equal.sym(Nat, Pk.lenn(BL.app(WP, [31, 139, 8])), Nat.add(P, 3n), eL))

# hd_scan's read of FLG
def HRD(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hW: {Nat.is_lt(Nat.add(N, 15n), Lk.Bd(d)) == True{} : Bool}, +P: Nat, +p: U32, +hp: {U32.to_nat(p) == P : Nat}, +hPN: {Nat.is_lt(N, P) == False{} : Bool}, +flg: U32, +Rest: List<&2, U32>, +hY: {List.drop(&2, U32, z, Nat.add(I, P)) == Con{31, Con{139, Con{8, Con{flg, Rest}}}} : List<&2, U32>}, +hfb: {U32.is_lt(flg, 256) == True{} : Bool}, +h4: {Nat.is_lt(N, Nat.add(P, 4n)) == False{} : Bool})
    -> {Words.byte_at(H2.AZ(d, Gj.ZW(z, I, N)), (p + 3 : U32)) == (H2.AZ(d, Gj.ZW(z, I, N)), flg) : Array<U32> & U32}:
  +hL = Gh.L15(Pk.lenn(Gj.ZW(z, I, N)), Lk.Bd(d), Gl.HL15(d, hd, h2, z, I, N, n, hn, hzI, hW, P, p, hp, hPN))
  +er = H2.RD(d, hd, h2, Gj.ZW(z, I, N), hL, BL.app(Gj.WP(z, I, P), [31, 139, 8]), Con{flg, List.take(&2, U32, Rest, Nat.sub(Nat.sub(N, P), 4n))}, HZ(z, I, N, hzI, P, hPN, flg, Rest, hY, h4), (p + 3 : U32), HP3(d, h2, z, I, N, hzI, hW, P, p, hp, hPN, h4))
  Equal.trans(Array<U32> & U32, Words.byte_at(H2.AZ(d, Gj.ZW(z, I, N)), (p + 3 : U32)), (H2.AZ(d, Gj.ZW(z, I, N)), U32.and(flg, 255)), (H2.AZ(d, Gj.ZW(z, I, N)), flg), er,
    Equal.cong(U32, Array<U32> & U32, v => (H2.AZ(d, Gj.ZW(z, I, N)), v), U32.and(flg, 255), flg, Nt.M255(flg, hfb)))

# Exported: a member's first bytes at the window's byte P, 4 of them in
# the window: the scanner starts there at HFix{10}
def HSE(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +hn: {U32.to_nat(n) == N : Nat}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +hW: {Nat.is_lt(Nat.add(N, 15n), Lk.Bd(d)) == True{} : Bool}, +P: Nat, +p: U32, +hp: {U32.to_nat(p) == P : Nat}, +hPN: {Nat.is_lt(N, P) == False{} : Bool}, +flg: U32, +Rest: List<&2, U32>, +hY: {List.drop(&2, U32, z, Nat.add(I, P)) == Con{31, Con{139, Con{8, Con{flg, Rest}}}} : List<&2, U32>}, +hfb: {U32.is_lt(flg, 256) == True{} : Bool}, -out: Array<U32>, +pos: U32, +total: U32, +eof: Bool, +h4: {Nat.is_lt(N, Nat.add(P, 4n)) == False{} : Bool})
    -> {Rr.hd_scan(Words.byte_at(H2.AZ(d, Gj.ZW(z, I, N)), (p + 3 : U32)), out, p, pos, n, total, eof) == Rr.Rd{Rr.at_byte(H2.AZ(d, Gj.ZW(z, I, N)), p, n, out, pos), 0, 0, total, pos, Rr.AScan{flg, Rr.HFix{10}}, eof, Rr.RGo{}} : Rr.Rd}:
  Equal.cong(Array<U32> & U32, Rr.Rd, r => Rr.hd_scan(r, out, p, pos, n, total, eof), Words.byte_at(H2.AZ(d, Gj.ZW(z, I, N)), (p + 3 : U32)), (H2.AZ(d, Gj.ZW(z, I, N)), flg), HRD(d, hd, h2, z, I, N, n, hn, hzI, hW, P, p, hp, hPN, flg, Rest, hY, hfb, h4))
