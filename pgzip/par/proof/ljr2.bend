# A good region's step as ljr1's HT wants it (PAR-PLAN.md 10): lhit3's JR1
# at the jobs of the regions before (ljr1's acc), the rest empty, the
# flag after it xk(x, ..) given as b (True: HT's H1 step; False: RUNL's).
import Base
import ../../../proof-kit/array.bend as Arr
import ../chain.bend as C
import ../resw.bend as Rw
import ./lgr.bend as Lg1
import ./lja.bend as Lj
import ./lfin.bend as Lfin
import ./lhit3.bend as Lh3
import ./ljr1.bend as Ljr

# Exported: the step of the region h = Hr{x, ..} (its chunks' jobs jl by
# lja's JCK, its last by lfin's LAST), from the jobs of rs0 at key kc
def HJ(+z: List<&2, U32>, +x: Lg1.Xd, +I: Nat, +N: Nat, +n: U32, +d: Nat, +ks: List<&2, Lg1.Cr>, +ms: List<&2, C.Mk>, +vn: U32, +inb: U32, +eof: Bool, +vs: U32, +kk: U32, +kc: U32, +hk: {kk == kc : U32},
    +rs0: List<&2, Ljr.Rg>, +T0: Arr.D.BT, +jl: List<&2, Lj.Jm>, +T: Arr.D.BT, +key: U32, +T2: Arr.D.BT, +b: Bool, +hb: {Lfin.xk(x, z, I, N, d) == b : Bool},
    +ej: {C.ja_cks(List.reverse.go(&1, C.Ck, Lg1.arrs(ks), []), C.Ja{Lj.jts(z, Lj.ones(Ljr.acc(rs0))), Arr.AR.toArr(T0), kk, True{}, []}, inb, eof, vs) == C.Ja{Lj.jts(z, Lj.ones(Lj.lap(jl, Ljr.acc(rs0)))), Arr.AR.toArr(T), key, True{}, []} : C.Ja},
    +ef: {C.ja_fin(Lg1.xw(x, z, I, N, n, d), Rw.blank(), ms, C.Ja{Lj.jts(z, Lj.ones(Lj.lap(jl, Ljr.acc(rs0)))), Arr.AR.toArr(T), key, True{}, []}, inb, eof, vs) == C.Ja{Lj.jts(z, Lj.ones(Con{Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}, Lj.lap(jl, Ljr.acc(rs0))})), Arr.AR.toArr(T2), Lfin.xq(x, inb), Lfin.xk(x, z, I, N, d), []} : C.Ja})
    -> {C.ja_step(Ljr.hsx(z, Ljr.Hr{x, I, N, n, d, ks, ms, vn, inb, eof, vs, kk}), C.Ja{Lj.jts(z, Lj.ones(Ljr.acc(rs0))), Arr.AR.toArr(T0), kc, True{}, []}) == C.Ja{Lj.jts(z, Lj.ones(Ljr.acc(Con{Ljr.Rg{jl, Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}}, rs0}))), Arr.AR.toArr(T2), Lfin.xq(x, inb), b, []} : C.Ja}:
  %hb : {C.ja_step(Ljr.hsx(z, Ljr.Hr{x, I, N, n, d, ks, ms, vn, inb, eof, vs, kk}), C.Ja{Lj.jts(z, Lj.ones(Ljr.acc(rs0))), Arr.AR.toArr(T0), kc, True{}, []}) == C.Ja{Lj.jts(z, Lj.ones(Ljr.acc(Con{Ljr.Rg{jl, Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}}, rs0}))), Arr.AR.toArr(T2), Lfin.xq(x, inb), _, []} : C.Ja}
  Lh3.JR1(z, x, I, N, n, d, ks, ms, vn, inb, eof, vs, kk, kc, hk, Ljr.acc(rs0), [], T0, jl, T, key, T2, ej, ef)
