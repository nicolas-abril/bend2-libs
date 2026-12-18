# Soundness S5: the window's view and the whole input's. In a window
# (z's bytes I .. I + N, eof when it reaches z's end) a step's bits read
# on the window's view (Wr.ew: N, or N + k at the end) are the same bits
# on the whole input's zero-padded view zv (s5rest), the reader at I + P
# (Wr.WX: the window's view, then the input past it, none at the end).
import Base
import ./spec.bend as S
import ./rbits.bend as RB
import ./reader.bend as Rd
import ./wput.bend as Wp
import ./wrun.bend as Wr
import ./s5rest.bend as S5r
import ./hblock.bend as Hb
import ./sv6.bend as V6
import ./sh4.bend as Sh4
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk

# the whole input's view, from its length written two ways
def ZW(+z: List<&2, U32>, +k: Nat, +P: Nat, +C: Nat, +buf: U32) -> {S5r.zv(z, k, P, C, buf) == Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), k), P, C, buf) : List<&2, Bool>}:
  Equal.cong(Nat, List<&2, Bool>, x => Rd.VW(Lk.rev_onto(z, []), Nat.add(x, k), P, C, buf), Pk.lenn(Lk.rev_onto(z, [])), Pk.lenn(z), Lk.ro.len0(z))

# Exported: the whole input's view at I + P is the window's, then wy
def ZX(eof: Bool, +z: List<&2, U32>, +k: Nat, +I: Nat, +N: Nat, +he: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool}, +P: Nat, +C: Nat, +buf: U32, +hP: {Bool.and(Bool.not(eof), Nat.is_lt(N, P)) == False{} : Bool})
    -> {S5r.zv(z, k, Nat.add(I, P), C, buf) == S.app(Rd.VW(Wp.win(z, I, N), Wr.ew(k, eof, N), P, C, buf), Wr.wy(k, eof, z, I, N)) : List<&2, Bool>}:
  Equal.trans(List<&2, Bool>, S5r.zv(z, k, Nat.add(I, P), C, buf), Rd.VW(Lk.rev_onto(z, []), Nat.add(Pk.lenn(z), k), Nat.add(I, P), C, buf), S.app(Rd.VW(Wp.win(z, I, N), Wr.ew(k, eof, N), P, C, buf), Wr.wy(k, eof, z, I, N)), ZW(z, k, Nat.add(I, P), C, buf), Wr.WX(k, eof, z, I, N, he, hzI, P, C, buf, hP))

# Exported: bits X read on the window's view are read on the whole
# input's, from I + P1 to I + P2
def HT(+eof: Bool, +z: List<&2, U32>, +k: Nat, +I: Nat, +N: Nat, +he: {Bool.or(Bool.not(eof), Nat.is_eq(Nat.add(I, N), Pk.lenn(z))) == True{} : Bool}, +hzI: {Nat.is_lt(Pk.lenn(z), Nat.add(I, N)) == False{} : Bool},
    +P1: Nat, +C1: Nat, +b1: U32, +hP1: {Bool.and(Bool.not(eof), Nat.is_lt(N, P1)) == False{} : Bool}, +P2: Nat, +C2: Nat, +b2: U32, +hP2: {Bool.and(Bool.not(eof), Nat.is_lt(N, P2)) == False{} : Bool},
    +X: List<&2, Bool>, +h: {Rd.VW(Wp.win(z, I, N), Wr.ew(k, eof, N), P1, C1, b1) == S.app(X, Rd.VW(Wp.win(z, I, N), Wr.ew(k, eof, N), P2, C2, b2)) : List<&2, Bool>})
    -> {S5r.zv(z, k, Nat.add(I, P1), C1, b1) == S.app(X, S5r.zv(z, k, Nat.add(I, P2), C2, b2)) : List<&2, Bool>}:
  +V2 = Rd.VW(Wp.win(z, I, N), Wr.ew(k, eof, N), P2, C2, b2)
  +Y = Wr.wy(k, eof, z, I, N)
  Equal.trans(List<&2, Bool>, S5r.zv(z, k, Nat.add(I, P1), C1, b1), S.app(Rd.VW(Wp.win(z, I, N), Wr.ew(k, eof, N), P1, C1, b1), Y), S.app(X, S5r.zv(z, k, Nat.add(I, P2), C2, b2)), ZX(eof, z, k, I, N, he, hzI, P1, C1, b1, hP1),
    Equal.trans(List<&2, Bool>, S.app(Rd.VW(Wp.win(z, I, N), Wr.ew(k, eof, N), P1, C1, b1), Y), S.app(S.app(X, V2), Y), S.app(X, S5r.zv(z, k, Nat.add(I, P2), C2, b2)), Equal.cong(List<&2, Bool>, List<&2, Bool>, w => S.app(w, Y), Rd.VW(Wp.win(z, I, N), Wr.ew(k, eof, N), P1, C1, b1), S.app(X, V2), h),
      Equal.trans(List<&2, Bool>, S.app(S.app(X, V2), Y), S.app(X, S.app(V2, Y)), S.app(X, S5r.zv(z, k, Nat.add(I, P2), C2, b2)), RB.app.assoc(X, V2, Y),
        Equal.cong(List<&2, Bool>, List<&2, Bool>, w => S.app(X, w), S.app(V2, Y), S5r.zv(z, k, Nat.add(I, P2), C2, b2), Equal.sym(List<&2, Bool>, S5r.zv(z, k, Nat.add(I, P2), C2, b2), S.app(V2, Y), ZX(eof, z, k, I, N, he, hzI, P2, C2, b2, hP2))))))

# Exported: a header's three bits [a, b, c] in front of R on the window's
# view: R is the view after the reader takes them
def HV3(+rs: List<&2, U32>, +E: Nat, +r: Hb.RS, +hi: {Hb.rinv(r) == True{} : Bool}, +hV: {Nat.is_lt(S.blen(Hb.rview(rs, E, r)), 128n) == False{} : Bool},
    +a: Bool, +b: Bool, +c: Bool, +R: List<&2, Bool>, +hv: {Hb.rview(rs, E, r) == S.app([a, b, c], R) : List<&2, Bool>}) -> {R == Hb.rview(rs, E, Hb.rk(rs, 3n, 3n, r)) : List<&2, Bool>}:
  +v = U32.and(Rd.mbuf(Rd.mloop(4n, rs, 3n, Hb.rpos(r), Hb.rbuf(r), Hb.rcnt(r), Hb.rP(r), Hb.rC(r))), Rd.mask(3n))
  Sh4.dr3.eq(a, b, c, v, R, Hb.rview(rs, E, Hb.rk(rs, 3n, 3n, r)), Equal.trans(List<&2, Bool>, S.app([a, b, c], R), Hb.rview(rs, E, r), S.app(S.bitsn(3n, v), Hb.rview(rs, E, Hb.rk(rs, 3n, 3n, r))), Equal.sym(List<&2, Bool>, Hb.rview(rs, E, r), S.app([a, b, c], R), hv), V6.BTA.v(rs, E, r, hi, 3n, {==}, hV)))
