# D1: the gzip loop's carry. The buffer a (most recent byte first, at least
# 32 KiB) is packed at depth D; carry_copy from byte p - 32768 into a zero
# tree of 13 levels gives the 13-level packing of R.carry(a), its last 32 KiB.
# At an offset of 4Q the words are copied (C4.CLQ); at 4Q + r (r = 1, 2, 3)
# each word joins the top 4 - r bytes of one source word with the low r of
# the next (C4.CSF, C4.CW1..3): the r bytes of P before the window and 4 - r
# zero bytes after it (AW.zr) make it a whole-word chain.
import Base
import ../../deflate/proof/array.bend as Arr
import ../../deflate/proof/packed.bend as Pk
import ../../deflate/proof/link.bend as Lk
import ../../deflate/roundtrip.bend as R
import ../../deflate/tar.bend as T
import ../core.bend as Tar
import ./aw.bend as AW
import ./cc.bend as CC
import ./cc3.bend as C3
import ./cc4.bend as C4

# Bounds
# ------
def LTD(+a: Nat, +B: Nat, h: {Nat.is_lt(1n+a, B) == True{} : Bool}) -> {Nat.is_lt(a, B) == True{} : Bool}:
  Arr.BP.lt.trans(a, 1n+a, B, Lk.lt.self(a), h)

def LTN(k: Nat, +a: Nat, +B: Nat, h: {Nat.is_lt(Nat.add(k, a), B) == True{} : Bool}) -> {Nat.is_lt(a, B) == True{} : Bool}:
  match k:
    case 0n:
      h
    case 1n+(+p):
      LTN(p, a, B, LTD(Nat.add(p, a), B, h))

def DD4(Q: Nat, +c: Nat) -> {Nat.double(Nat.double(Nat.add(Q, c))) == Nat.add(Nat.double(Nat.double(Q)), Nat.double(Nat.double(c))) : Nat}:
  match Q:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, z => 4n+z, Nat.double(Nat.double(Nat.add(p, c))), Nat.add(Nat.double(Nat.double(p)), Nat.double(Nat.double(c))), DD4(p, c))

# r + a == r + b: a == b
def SUBC(+r: Nat, +a: Nat, +b: Nat, e: {Nat.add(r, a) == Nat.add(r, b) : Nat}) -> {a == b : Nat}:
  Equal.trans(Nat, a, Nat.sub(Nat.add(r, a), r), b, Equal.sym(Nat, Nat.sub(Nat.add(r, a), r), a, Arr.V.Sub.add(r, a)),
    Equal.trans(Nat, Nat.sub(Nat.add(r, a), r), Nat.sub(Nat.add(r, b), r), b, Equal.cong(Nat, Nat, z => Nat.sub(z, r), Nat.add(r, a), Nat.add(r, b), e), Arr.V.Sub.add(r, b)))

# 4Q + 4M + 3 bytes below 4P: words Q .. Q + M below P
def QBG(+Q: Nat, +P: Nat, +M: Nat, h: {Nat.is_lt(3n+Nat.add(Nat.double(Nat.double(M)), Nat.double(Nat.double(Q))), Nat.double(Nat.double(P))) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Q, M), P) == True{} : Bool}:
  +X = Nat.add(Q, M)
  +e1 = Equal.trans(Nat, Nat.double(Nat.double(X)), Nat.add(Nat.double(Nat.double(Q)), Nat.double(Nat.double(M))), Nat.add(Nat.double(Nat.double(M)), Nat.double(Nat.double(Q))), DD4(Q, M), Arr.C4.Nat.add_comm(Nat.double(Nat.double(Q)), Nat.double(Nat.double(M))))
  +h1 = Equal.trans(Bool, Nat.is_lt(3n+Nat.double(Nat.double(X)), Nat.double(Nat.double(P))), Nat.is_lt(3n+Nat.add(Nat.double(Nat.double(M)), Nat.double(Nat.double(Q))), Nat.double(Nat.double(P))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(3n+z, Nat.double(Nat.double(P))), Nat.double(Nat.double(X)), Nat.add(Nat.double(Nat.double(M)), Nat.double(Nat.double(Q))), e1), h)
  +h2 = Pk.q4.lt(3n+Nat.double(Nat.double(X)), P, h1)
  Equal.trans(Bool, Nat.is_lt(X, P), Nat.is_lt(Pk.q4(3n+Nat.double(Nat.double(X))), P), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, P), X, Pk.q4(3n+Nat.double(Nat.double(X))), Equal.sym(Nat, Pk.q4(3n+Nat.double(Nat.double(X))), X, Pk.q4.c3(X))), h2)

# the window of 4M bytes after 4Q + r, and 3 more, below 4P: words Q .. Q + M below P
def HQG(+P: Nat, +M: Nat, +Q: Nat, +r: Nat, +L: Nat, +W: Nat, +X: Nat, eX: {X == Nat.add(W, L) : Nat}, hW: {W == Nat.double(Nat.double(M)) : Nat}, hLr: {Nat.add(Nat.double(Nat.double(Q)), r) == L : Nat}, hbB: {Nat.is_lt(3n+X, Nat.double(Nat.double(P))) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Q, M), P) == True{} : Bool}:
  +B = Nat.double(Nat.double(P))
  +dM = Nat.double(Nat.double(M))
  +dQ = Nat.double(Nat.double(Q))
  +e1 = Equal.trans(Nat, X, Nat.add(W, L), Nat.add(dM, Nat.add(dQ, r)), eX,
    Equal.trans(Nat, Nat.add(W, L), Nat.add(dM, L), Nat.add(dM, Nat.add(dQ, r)), Equal.cong(Nat, Nat, z => Nat.add(z, L), W, dM, hW), Equal.cong(Nat, Nat, z => Nat.add(dM, z), L, Nat.add(dQ, r), Equal.sym(Nat, Nat.add(dQ, r), L, hLr))))
  +e2 = Equal.trans(Nat, Nat.add(Nat.add(dM, dQ), r), Nat.add(dM, Nat.add(dQ, r)), X, Arr.C4.Nat.add_assoc(dM, dQ, r), Equal.sym(Nat, X, Nat.add(dM, Nat.add(dQ, r)), e1))
  +hm = Equal.trans(Bool, Nat.is_lt(Nat.add(3n+Nat.add(dM, dQ), r), B), Nat.is_lt(3n+X, B), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(3n+z, B), Nat.add(Nat.add(dM, dQ), r), X, e2), hbB)
  QBG(Q, P, M, Arr.V.Lt.mono(3n+Nat.add(dM, dQ), r, B, hm))

# The aligned carry: word Q on
def AL(+D: Nat, +hd: {Nat.is_lt(D, 30n) == True{} : Bool}, +Wo: List<&2, U32>, +P: List<&2, U32>, +Q: Nat, +off: U32, +hW: {Pk.lenn(Wo) == 32768n : Nat}, +hL: {Pk.lenn(P) == Nat.double(Nat.double(Q)) : Nat}, +hq: {U32.to_nat((off >> 2n : U32)) == Q : Nat}, +hA: {U32.and(off, 3) == Pk.c4(0n) : U32}, +hQ: {Nat.is_lt(Nat.add(Q, 8192n), Arr.AR.P2(D)) == True{} : Bool}, +hbB: {Nat.is_lt(3n+Pk.lenn(Lk.rev_onto(Wo, P)), Lk.Bd(D)) == True{} : Bool}) -> {Tar.carry_copy(Arr.AR.toArr(Pk.packr(D, Lk.rev_onto(Wo, P))), off, Arr.AR.toArr(Pk.Zt(13n))) == Tar.Gc{Arr.AR.toArr(Pk.packr(D, Lk.rev_onto(Wo, P))), Arr.AR.toArr(Pk.packr(13n, Lk.rev_onto(Wo, [])))} : Tar.Gc}:
  +hxW = Equal.trans(Nat, Pk.r4(Pk.lenn(Wo)), Pk.r4(32768n), 0n, Equal.cong(Nat, Nat, z => Pk.r4(z), Pk.lenn(Wo), 32768n, hW), {==})
  +eL0 = Equal.trans(Nat, Pk.lenn(Lk.rev_onto(Wo, [])), Nat.add(Pk.lenn(Wo), 0n), 32768n, CC.LR(Wo, []), Equal.trans(Nat, Nat.add(Pk.lenn(Wo), 0n), Pk.lenn(Wo), 32768n, Arr.C4.Nat.add_zero(Pk.lenn(Wo)), hW))
  +hb13 = Equal.trans(Bool, Nat.is_lt(Pk.lenn(Lk.rev_onto(Wo, [])), 1n+Nat.double(Nat.double(Arr.AR.P2(13n)))), Nat.is_lt(32768n, 1n+Nat.double(Nat.double(Arr.AR.P2(13n)))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+Nat.double(Nat.double(Arr.AR.P2(13n)))), Pk.lenn(Lk.rev_onto(Wo, [])), 32768n, eL0), {==})
  +T13 = CC.pw(13n, CC.wl(Wo), Pk.Zt(13n), 0n)
  +eT = CC.PW(13n, Wo, [], 0n, hxW, {==}, hb13)
  +h32 = Arr.BP.lt.trans(D, 30n, 32n, hd, {==})
  +ws = CC.wl(Wo)
  +X = Pk.lenn(Lk.rev_onto(Wo, P))
  +hn = Equal.trans(Nat, Pk.lenn(ws), Pk.q4(Pk.lenn(Wo)), 8192n, CC.wl.len(Wo), Equal.cong(Nat, Nat, z => Pk.q4(z), Pk.lenn(Wo), 32768n, hW))
  +hbS = Arr.V.Lt.succ(X, Lk.Bd(D), LTN(3n, X, Lk.Bd(D), hbB))
  +S = CC.pw(D, ws, Pk.packr(D, P), Q)
  +eS = CC.PW(D, Wo, P, Q, hxW, hL, hbS)
  +h1 = Arr.V.Lt.succ(Nat.add(Q, Pk.lenn(ws)), Arr.AR.P2(D), Equal.trans(Bool, Nat.is_lt(Nat.add(Q, Pk.lenn(ws)), Arr.AR.P2(D)), Nat.is_lt(Nat.add(Q, 8192n), Arr.AR.P2(D)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(Q, z), Arr.AR.P2(D)), Pk.lenn(ws), 8192n, hn), hQ))
  +hn0 = Equal.trans(Nat, Nat.add(0n, Pk.lenn(ws)), Pk.lenn(ws), 8192n, {==}, hn)
  +h2 = Equal.trans(Bool, Nat.is_lt(Nat.add(0n, Pk.lenn(ws)), 1n+Arr.AR.P2(13n)), Nat.is_lt(8192n, 1n+Arr.AR.P2(13n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+Arr.AR.P2(13n)), Nat.add(0n, Pk.lenn(ws)), 8192n, hn0), {==})
  +core = C4.CLQ(D, h32, 13n, {==}, ws, Pk.packr(D, P), Pk.packr.perf(D, P), Pk.Zt(13n), Pk.Zt.perf(13n), (off >> 2n : U32), Q, hq, 0, 0n, {==}, Q, Arr.C4.Nat.add_zero(Q), h1, h2)
  +en = Equal.cong(Nat, Tar.Gc, z => Tar.cw_loop(z, Tar.Gc{Arr.AR.toArr(S), Arr.AR.toArr(Pk.Zt(13n))}, (off >> 2n : U32), 0), 8192n, Pk.lenn(ws), Equal.sym(Nat, Pk.lenn(ws), 8192n, hn))
  +c1 = Equal.cong(U32, Tar.Gc, z => Tar.carry_go(Arr.AR.toArr(S), off, Arr.AR.toArr(Pk.Zt(13n)), U32.is_eq(z, 0)), U32.and(off, 3), Pk.c4(0n), hA)
  %Equal.sym(Arr.D.BT, Pk.packr(D, Lk.rev_onto(Wo, P)), S, eS) : {Tar.carry_copy(Arr.AR.toArr(_), off, Arr.AR.toArr(Pk.Zt(13n))) == Tar.Gc{Arr.AR.toArr(_), Arr.AR.toArr(Pk.packr(13n, Lk.rev_onto(Wo, [])))} : Tar.Gc}
  %Equal.sym(Arr.D.BT, Pk.packr(13n, Lk.rev_onto(Wo, [])), T13, eT) : {Tar.carry_copy(Arr.AR.toArr(S), off, Arr.AR.toArr(Pk.Zt(13n))) == Tar.Gc{Arr.AR.toArr(S), Arr.AR.toArr(_)} : Tar.Gc}
  Equal.trans(Tar.Gc, Tar.carry_go(Arr.AR.toArr(S), off, Arr.AR.toArr(Pk.Zt(13n)), U32.is_eq(U32.and(off, 3), 0)), Tar.carry_go(Arr.AR.toArr(S), off, Arr.AR.toArr(Pk.Zt(13n)), U32.is_eq(Pk.c4(0n), 0)), Tar.Gc{Arr.AR.toArr(S), Arr.AR.toArr(T13)}, c1,
    Equal.trans(Tar.Gc, Tar.cw_loop(8192n, Tar.Gc{Arr.AR.toArr(S), Arr.AR.toArr(Pk.Zt(13n))}, (off >> 2n : U32), 0), Tar.cw_loop(Pk.lenn(ws), Tar.Gc{Arr.AR.toArr(S), Arr.AR.toArr(Pk.Zt(13n))}, (off >> 2n : U32), 0), Tar.Gc{Arr.AR.toArr(S), Arr.AR.toArr(T13)}, en, core))

# A shift of 1 byte
def UN1(+D: Nat, +hd: {Nat.is_lt(D, 30n) == True{} : Bool}, +z0: U32, +Pr: List<&2, U32>, +w0: U32, +w1: U32, +w2: U32, +Wr: List<&2, U32>, +Q: Nat, +off: U32, +hW: {Pk.lenn(Con{w0, Con{w1, Con{w2, Wr}}}) == 32768n : Nat}, +hL: {Pk.lenn(Pr) == Nat.double(Nat.double(Q)) : Nat}, +hq: {U32.to_nat((off >> 2n : U32)) == Q : Nat}, +hA: {U32.and(off, 3) == Pk.c4(1n) : U32}, +hQ: {Nat.is_lt(Nat.add(Q, 8192n), Arr.AR.P2(D)) == True{} : Bool}, +hbB: {Nat.is_lt(3n+Pk.lenn(Lk.rev_onto(Con{w0, Con{w1, Con{w2, Wr}}}, Con{z0, Pr})), Lk.Bd(D)) == True{} : Bool}) -> {Tar.carry_copy(Arr.AR.toArr(Pk.packr(D, Lk.rev_onto(Con{w0, Con{w1, Con{w2, Wr}}}, Con{z0, Pr}))), off, Arr.AR.toArr(Pk.Zt(13n))) == Tar.Gc{Arr.AR.toArr(Pk.packr(D, Lk.rev_onto(Con{w0, Con{w1, Con{w2, Wr}}}, Con{z0, Pr}))), Arr.AR.toArr(Pk.packr(13n, Lk.rev_onto(Con{w0, Con{w1, Con{w2, Wr}}}, [])))} : Tar.Gc}:
  +hxW = Equal.trans(Nat, Pk.r4(Pk.lenn(Con{w0, Con{w1, Con{w2, Wr}}})), Pk.r4(32768n), 0n, Equal.cong(Nat, Nat, z => Pk.r4(z), Pk.lenn(Con{w0, Con{w1, Con{w2, Wr}}}), 32768n, hW), {==})
  +eL0 = Equal.trans(Nat, Pk.lenn(Lk.rev_onto(Con{w0, Con{w1, Con{w2, Wr}}}, [])), Nat.add(Pk.lenn(Con{w0, Con{w1, Con{w2, Wr}}}), 0n), 32768n, CC.LR(Con{w0, Con{w1, Con{w2, Wr}}}, []), Equal.trans(Nat, Nat.add(Pk.lenn(Con{w0, Con{w1, Con{w2, Wr}}}), 0n), Pk.lenn(Con{w0, Con{w1, Con{w2, Wr}}}), 32768n, Arr.C4.Nat.add_zero(Pk.lenn(Con{w0, Con{w1, Con{w2, Wr}}})), hW))
  +hb13 = Equal.trans(Bool, Nat.is_lt(Pk.lenn(Lk.rev_onto(Con{w0, Con{w1, Con{w2, Wr}}}, [])), 1n+Nat.double(Nat.double(Arr.AR.P2(13n)))), Nat.is_lt(32768n, 1n+Nat.double(Nat.double(Arr.AR.P2(13n)))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+Nat.double(Nat.double(Arr.AR.P2(13n)))), Pk.lenn(Lk.rev_onto(Con{w0, Con{w1, Con{w2, Wr}}}, [])), 32768n, eL0), {==})
  +T13 = CC.pw(13n, CC.wl(Con{w0, Con{w1, Con{w2, Wr}}}), Pk.Zt(13n), 0n)
  +eT = CC.PW(13n, Con{w0, Con{w1, Con{w2, Wr}}}, [], 0n, hxW, {==}, hb13)
  +h32 = Arr.BP.lt.trans(D, 30n, 32n, hd, {==})
  +eLen = Equal.trans(Nat, Pk.lenn(C3.app(Wr, T.zeros(3n))), Nat.add(Pk.lenn(Wr), 3n), 32768n, C4.LAPP(Wr, T.zeros(3n)), Equal.trans(Nat, Nat.add(Pk.lenn(Wr), 3n), Nat.add(3n, Pk.lenn(Wr)), 32768n, Arr.C4.Nat.add_comm(Pk.lenn(Wr), 3n), hW))
  +hxU = Equal.trans(Nat, Pk.r4(Pk.lenn(C3.app(Wr, T.zeros(3n)))), Pk.r4(32768n), 0n, Equal.cong(Nat, Nat, z => Pk.r4(z), Pk.lenn(C3.app(Wr, T.zeros(3n))), 32768n, eLen), {==})
  +X = Pk.lenn(Lk.rev_onto(Con{w0, Con{w1, Con{w2, Wr}}}, Con{z0, Pr}))
  +eLU = Equal.trans(Nat, Pk.lenn(Lk.rev_onto(C3.app(Con{w0, Con{w1, Con{w2, Wr}}}, T.zeros(3n)), Con{z0, Pr})), Pk.lenn(Lk.rev_onto(T.zeros(3n), Lk.rev_onto(Con{w0, Con{w1, Con{w2, Wr}}}, Con{z0, Pr}))), Nat.add(Pk.lenn(T.zeros(3n)), X), Equal.cong(List<&2, U32>, Nat, z => Pk.lenn(z), Lk.rev_onto(C3.app(Con{w0, Con{w1, Con{w2, Wr}}}, T.zeros(3n)), Con{z0, Pr}), Lk.rev_onto(T.zeros(3n), Lk.rev_onto(Con{w0, Con{w1, Con{w2, Wr}}}, Con{z0, Pr})), Equal.sym(List<&2, U32>, Lk.rev_onto(T.zeros(3n), Lk.rev_onto(Con{w0, Con{w1, Con{w2, Wr}}}, Con{z0, Pr})), Lk.rev_onto(C3.app(Con{w0, Con{w1, Con{w2, Wr}}}, T.zeros(3n)), Con{z0, Pr}), C4.RA(Con{w0, Con{w1, Con{w2, Wr}}}, T.zeros(3n), Con{z0, Pr}))), CC.LR(T.zeros(3n), Lk.rev_onto(Con{w0, Con{w1, Con{w2, Wr}}}, Con{z0, Pr})))
  +hbU = Equal.trans(Bool, Nat.is_lt(Pk.lenn(Lk.rev_onto(C3.app(Con{w0, Con{w1, Con{w2, Wr}}}, T.zeros(3n)), Con{z0, Pr})), 1n+Lk.Bd(D)), Nat.is_lt(Nat.add(Pk.lenn(T.zeros(3n)), X), 1n+Lk.Bd(D)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+Lk.Bd(D)), Pk.lenn(Lk.rev_onto(C3.app(Con{w0, Con{w1, Con{w2, Wr}}}, T.zeros(3n)), Con{z0, Pr})), Nat.add(Pk.lenn(T.zeros(3n)), X), eLU), LTN(1n, 2n+X, Lk.Bd(D), hbB))
  +S = CC.pw(D, CC.wl(Con{z0, Con{w0, Con{w1, Con{w2, C3.app(Wr, T.zeros(3n))}}}}), Pk.packr(D, Pr), Q)
  +eS = Equal.trans(Arr.D.BT, Pk.packr(D, Lk.rev_onto(Con{w0, Con{w1, Con{w2, Wr}}}, Con{z0, Pr})), Pk.packr(D, Lk.rev_onto(T.zeros(3n), Lk.rev_onto(Con{w0, Con{w1, Con{w2, Wr}}}, Con{z0, Pr}))), S, Equal.sym(Arr.D.BT, Pk.packr(D, Lk.rev_onto(T.zeros(3n), Lk.rev_onto(Con{w0, Con{w1, Con{w2, Wr}}}, Con{z0, Pr}))), Pk.packr(D, Lk.rev_onto(Con{w0, Con{w1, Con{w2, Wr}}}, Con{z0, Pr})), AW.zr(D, 3n, Lk.rev_onto(Con{w0, Con{w1, Con{w2, Wr}}}, Con{z0, Pr}))),
    Equal.trans(Arr.D.BT, Pk.packr(D, Lk.rev_onto(T.zeros(3n), Lk.rev_onto(Con{w0, Con{w1, Con{w2, Wr}}}, Con{z0, Pr}))), Pk.packr(D, Lk.rev_onto(C3.app(Con{w0, Con{w1, Con{w2, Wr}}}, T.zeros(3n)), Con{z0, Pr})), S, Equal.cong(List<&2, U32>, Arr.D.BT, z => Pk.packr(D, z), Lk.rev_onto(T.zeros(3n), Lk.rev_onto(Con{w0, Con{w1, Con{w2, Wr}}}, Con{z0, Pr})), Lk.rev_onto(C3.app(Con{w0, Con{w1, Con{w2, Wr}}}, T.zeros(3n)), Con{z0, Pr}), C4.RA(Con{w0, Con{w1, Con{w2, Wr}}}, T.zeros(3n), Con{z0, Pr})), CC.PW(D, Con{z0, Con{w0, Con{w1, Con{w2, C3.app(Wr, T.zeros(3n))}}}}, Pr, Q, hxU, hL, hbU)))
  +hn = Equal.trans(Nat, Pk.lenn(CC.wl(C3.app(Wr, T.zeros(3n)))), Pk.q4(Pk.lenn(C3.app(Wr, T.zeros(3n)))), 8192n, CC.wl.len(C3.app(Wr, T.zeros(3n))), Equal.cong(Nat, Nat, z => Pk.q4(z), Pk.lenn(C3.app(Wr, T.zeros(3n))), 32768n, eLen))
  +h1 = Equal.trans(Bool, Nat.is_lt(Nat.add(Q, Pk.lenn(CC.wl(C3.app(Wr, T.zeros(3n))))), Arr.AR.P2(D)), Nat.is_lt(Nat.add(Q, 8192n), Arr.AR.P2(D)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(Q, z), Arr.AR.P2(D)), Pk.lenn(CC.wl(C3.app(Wr, T.zeros(3n)))), 8192n, hn), hQ)
  +h2 = Equal.trans(Bool, Nat.is_lt(Pk.lenn(CC.wl(C3.app(Wr, T.zeros(3n)))), 1n+Arr.AR.P2(13n)), Nat.is_lt(8192n, 1n+Arr.AR.P2(13n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+Arr.AR.P2(13n)), Pk.lenn(CC.wl(C3.app(Wr, T.zeros(3n)))), 8192n, hn), {==})
  +core = C4.CSF(D, h32, 13n, {==}, CC.W4(z0, w0, w1, w2), CC.wl(C3.app(Wr, T.zeros(3n))), Pk.packr(D, Pr), Pk.packr.perf(D, Pr), Pk.Zt(13n), Pk.Zt.perf(13n), (off >> 2n : U32), Q, hq, U32.shln(Pk.c4(1n), 3n), hn, h1, h2)
  +ecw = Equal.trans(List<&2, U32>, C4.cwl(CC.wl(C3.app(Wr, T.zeros(3n))), CC.W4(z0, w0, w1, w2), U32.shln(1, 8n), U32.shln(1, 24n)), CC.wl(C3.app(Con{w0, Con{w1, Con{w2, Wr}}}, T.zeros(3n))), CC.wl(Con{w0, Con{w1, Con{w2, Wr}}}), C4.CW1(C3.app(Wr, T.zeros(3n)), z0, w0, w1, w2, hxU), C4.WLP(Con{w0, Con{w1, Con{w2, Wr}}}, T.zeros(3n), hxW, {==}))
  +d1 = Equal.cong(List<&2, U32>, Tar.Gc, z => Tar.Gc{Arr.AR.toArr(S), Arr.AR.toArr(CC.pw(13n, z, Pk.Zt(13n), 0n))}, C4.cwl(CC.wl(C3.app(Wr, T.zeros(3n))), CC.W4(z0, w0, w1, w2), U32.shln(1, 8n), U32.shln(1, 24n)), CC.wl(Con{w0, Con{w1, Con{w2, Wr}}}), ecw)
  +c1 = Equal.cong(U32, Tar.Gc, z => Tar.carry_go(Arr.AR.toArr(S), off, Arr.AR.toArr(Pk.Zt(13n)), U32.is_eq(z, 0)), U32.and(off, 3), Pk.c4(1n), hA)
  +c2 = Equal.cong(U32, Tar.Gc, z => Tar.cs_first(Array.get(U32, Arr.AR.toArr(S), (off >> 2n : U32)), Arr.AR.toArr(Pk.Zt(13n)), (off >> 2n : U32), U32.shln(z, 3n)), U32.and(off, 3), Pk.c4(1n), hA)
  %Equal.sym(Arr.D.BT, Pk.packr(D, Lk.rev_onto(Con{w0, Con{w1, Con{w2, Wr}}}, Con{z0, Pr})), S, eS) : {Tar.carry_copy(Arr.AR.toArr(_), off, Arr.AR.toArr(Pk.Zt(13n))) == Tar.Gc{Arr.AR.toArr(_), Arr.AR.toArr(Pk.packr(13n, Lk.rev_onto(Con{w0, Con{w1, Con{w2, Wr}}}, [])))} : Tar.Gc}
  %Equal.sym(Arr.D.BT, Pk.packr(13n, Lk.rev_onto(Con{w0, Con{w1, Con{w2, Wr}}}, [])), T13, eT) : {Tar.carry_copy(Arr.AR.toArr(S), off, Arr.AR.toArr(Pk.Zt(13n))) == Tar.Gc{Arr.AR.toArr(S), Arr.AR.toArr(_)} : Tar.Gc}
  Equal.trans(Tar.Gc, Tar.carry_go(Arr.AR.toArr(S), off, Arr.AR.toArr(Pk.Zt(13n)), U32.is_eq(U32.and(off, 3), 0)), Tar.carry_go(Arr.AR.toArr(S), off, Arr.AR.toArr(Pk.Zt(13n)), U32.is_eq(Pk.c4(1n), 0)), Tar.Gc{Arr.AR.toArr(S), Arr.AR.toArr(T13)}, c1,
    Equal.trans(Tar.Gc, Tar.cs_first(Array.get(U32, Arr.AR.toArr(S), (off >> 2n : U32)), Arr.AR.toArr(Pk.Zt(13n)), (off >> 2n : U32), U32.shln(U32.and(off, 3), 3n)), Tar.cs_first(Array.get(U32, Arr.AR.toArr(S), (off >> 2n : U32)), Arr.AR.toArr(Pk.Zt(13n)), (off >> 2n : U32), U32.shln(Pk.c4(1n), 3n)), Tar.Gc{Arr.AR.toArr(S), Arr.AR.toArr(T13)}, c2,
      Equal.trans(Tar.Gc, Tar.cs_first(Array.get(U32, Arr.AR.toArr(S), (off >> 2n : U32)), Arr.AR.toArr(Pk.Zt(13n)), (off >> 2n : U32), U32.shln(Pk.c4(1n), 3n)), Tar.Gc{Arr.AR.toArr(S), Arr.AR.toArr(CC.pw(13n, C4.cwl(CC.wl(C3.app(Wr, T.zeros(3n))), CC.W4(z0, w0, w1, w2), U32.shln(1, 8n), U32.shln(1, 24n)), Pk.Zt(13n), 0n))}, Tar.Gc{Arr.AR.toArr(S), Arr.AR.toArr(T13)}, core, d1)))

# A shift of 2 bytes
def UN2(+D: Nat, +hd: {Nat.is_lt(D, 30n) == True{} : Bool}, +z0: U32, +z1: U32, +Pr: List<&2, U32>, +w0: U32, +w1: U32, +Wr: List<&2, U32>, +Q: Nat, +off: U32, +hW: {Pk.lenn(Con{w0, Con{w1, Wr}}) == 32768n : Nat}, +hL: {Pk.lenn(Pr) == Nat.double(Nat.double(Q)) : Nat}, +hq: {U32.to_nat((off >> 2n : U32)) == Q : Nat}, +hA: {U32.and(off, 3) == Pk.c4(2n) : U32}, +hQ: {Nat.is_lt(Nat.add(Q, 8192n), Arr.AR.P2(D)) == True{} : Bool}, +hbB: {Nat.is_lt(3n+Pk.lenn(Lk.rev_onto(Con{w0, Con{w1, Wr}}, Con{z1, Con{z0, Pr}})), Lk.Bd(D)) == True{} : Bool}) -> {Tar.carry_copy(Arr.AR.toArr(Pk.packr(D, Lk.rev_onto(Con{w0, Con{w1, Wr}}, Con{z1, Con{z0, Pr}}))), off, Arr.AR.toArr(Pk.Zt(13n))) == Tar.Gc{Arr.AR.toArr(Pk.packr(D, Lk.rev_onto(Con{w0, Con{w1, Wr}}, Con{z1, Con{z0, Pr}}))), Arr.AR.toArr(Pk.packr(13n, Lk.rev_onto(Con{w0, Con{w1, Wr}}, [])))} : Tar.Gc}:
  +hxW = Equal.trans(Nat, Pk.r4(Pk.lenn(Con{w0, Con{w1, Wr}})), Pk.r4(32768n), 0n, Equal.cong(Nat, Nat, z => Pk.r4(z), Pk.lenn(Con{w0, Con{w1, Wr}}), 32768n, hW), {==})
  +eL0 = Equal.trans(Nat, Pk.lenn(Lk.rev_onto(Con{w0, Con{w1, Wr}}, [])), Nat.add(Pk.lenn(Con{w0, Con{w1, Wr}}), 0n), 32768n, CC.LR(Con{w0, Con{w1, Wr}}, []), Equal.trans(Nat, Nat.add(Pk.lenn(Con{w0, Con{w1, Wr}}), 0n), Pk.lenn(Con{w0, Con{w1, Wr}}), 32768n, Arr.C4.Nat.add_zero(Pk.lenn(Con{w0, Con{w1, Wr}})), hW))
  +hb13 = Equal.trans(Bool, Nat.is_lt(Pk.lenn(Lk.rev_onto(Con{w0, Con{w1, Wr}}, [])), 1n+Nat.double(Nat.double(Arr.AR.P2(13n)))), Nat.is_lt(32768n, 1n+Nat.double(Nat.double(Arr.AR.P2(13n)))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+Nat.double(Nat.double(Arr.AR.P2(13n)))), Pk.lenn(Lk.rev_onto(Con{w0, Con{w1, Wr}}, [])), 32768n, eL0), {==})
  +T13 = CC.pw(13n, CC.wl(Con{w0, Con{w1, Wr}}), Pk.Zt(13n), 0n)
  +eT = CC.PW(13n, Con{w0, Con{w1, Wr}}, [], 0n, hxW, {==}, hb13)
  +h32 = Arr.BP.lt.trans(D, 30n, 32n, hd, {==})
  +eLen = Equal.trans(Nat, Pk.lenn(C3.app(Wr, T.zeros(2n))), Nat.add(Pk.lenn(Wr), 2n), 32768n, C4.LAPP(Wr, T.zeros(2n)), Equal.trans(Nat, Nat.add(Pk.lenn(Wr), 2n), Nat.add(2n, Pk.lenn(Wr)), 32768n, Arr.C4.Nat.add_comm(Pk.lenn(Wr), 2n), hW))
  +hxU = Equal.trans(Nat, Pk.r4(Pk.lenn(C3.app(Wr, T.zeros(2n)))), Pk.r4(32768n), 0n, Equal.cong(Nat, Nat, z => Pk.r4(z), Pk.lenn(C3.app(Wr, T.zeros(2n))), 32768n, eLen), {==})
  +X = Pk.lenn(Lk.rev_onto(Con{w0, Con{w1, Wr}}, Con{z1, Con{z0, Pr}}))
  +eLU = Equal.trans(Nat, Pk.lenn(Lk.rev_onto(C3.app(Con{w0, Con{w1, Wr}}, T.zeros(2n)), Con{z1, Con{z0, Pr}})), Pk.lenn(Lk.rev_onto(T.zeros(2n), Lk.rev_onto(Con{w0, Con{w1, Wr}}, Con{z1, Con{z0, Pr}}))), Nat.add(Pk.lenn(T.zeros(2n)), X), Equal.cong(List<&2, U32>, Nat, z => Pk.lenn(z), Lk.rev_onto(C3.app(Con{w0, Con{w1, Wr}}, T.zeros(2n)), Con{z1, Con{z0, Pr}}), Lk.rev_onto(T.zeros(2n), Lk.rev_onto(Con{w0, Con{w1, Wr}}, Con{z1, Con{z0, Pr}})), Equal.sym(List<&2, U32>, Lk.rev_onto(T.zeros(2n), Lk.rev_onto(Con{w0, Con{w1, Wr}}, Con{z1, Con{z0, Pr}})), Lk.rev_onto(C3.app(Con{w0, Con{w1, Wr}}, T.zeros(2n)), Con{z1, Con{z0, Pr}}), C4.RA(Con{w0, Con{w1, Wr}}, T.zeros(2n), Con{z1, Con{z0, Pr}}))), CC.LR(T.zeros(2n), Lk.rev_onto(Con{w0, Con{w1, Wr}}, Con{z1, Con{z0, Pr}})))
  +hbU = Equal.trans(Bool, Nat.is_lt(Pk.lenn(Lk.rev_onto(C3.app(Con{w0, Con{w1, Wr}}, T.zeros(2n)), Con{z1, Con{z0, Pr}})), 1n+Lk.Bd(D)), Nat.is_lt(Nat.add(Pk.lenn(T.zeros(2n)), X), 1n+Lk.Bd(D)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+Lk.Bd(D)), Pk.lenn(Lk.rev_onto(C3.app(Con{w0, Con{w1, Wr}}, T.zeros(2n)), Con{z1, Con{z0, Pr}})), Nat.add(Pk.lenn(T.zeros(2n)), X), eLU), LTN(2n, 1n+X, Lk.Bd(D), hbB))
  +S = CC.pw(D, CC.wl(Con{z0, Con{z1, Con{w0, Con{w1, C3.app(Wr, T.zeros(2n))}}}}), Pk.packr(D, Pr), Q)
  +eS = Equal.trans(Arr.D.BT, Pk.packr(D, Lk.rev_onto(Con{w0, Con{w1, Wr}}, Con{z1, Con{z0, Pr}})), Pk.packr(D, Lk.rev_onto(T.zeros(2n), Lk.rev_onto(Con{w0, Con{w1, Wr}}, Con{z1, Con{z0, Pr}}))), S, Equal.sym(Arr.D.BT, Pk.packr(D, Lk.rev_onto(T.zeros(2n), Lk.rev_onto(Con{w0, Con{w1, Wr}}, Con{z1, Con{z0, Pr}}))), Pk.packr(D, Lk.rev_onto(Con{w0, Con{w1, Wr}}, Con{z1, Con{z0, Pr}})), AW.zr(D, 2n, Lk.rev_onto(Con{w0, Con{w1, Wr}}, Con{z1, Con{z0, Pr}}))),
    Equal.trans(Arr.D.BT, Pk.packr(D, Lk.rev_onto(T.zeros(2n), Lk.rev_onto(Con{w0, Con{w1, Wr}}, Con{z1, Con{z0, Pr}}))), Pk.packr(D, Lk.rev_onto(C3.app(Con{w0, Con{w1, Wr}}, T.zeros(2n)), Con{z1, Con{z0, Pr}})), S, Equal.cong(List<&2, U32>, Arr.D.BT, z => Pk.packr(D, z), Lk.rev_onto(T.zeros(2n), Lk.rev_onto(Con{w0, Con{w1, Wr}}, Con{z1, Con{z0, Pr}})), Lk.rev_onto(C3.app(Con{w0, Con{w1, Wr}}, T.zeros(2n)), Con{z1, Con{z0, Pr}}), C4.RA(Con{w0, Con{w1, Wr}}, T.zeros(2n), Con{z1, Con{z0, Pr}})), CC.PW(D, Con{z0, Con{z1, Con{w0, Con{w1, C3.app(Wr, T.zeros(2n))}}}}, Pr, Q, hxU, hL, hbU)))
  +hn = Equal.trans(Nat, Pk.lenn(CC.wl(C3.app(Wr, T.zeros(2n)))), Pk.q4(Pk.lenn(C3.app(Wr, T.zeros(2n)))), 8192n, CC.wl.len(C3.app(Wr, T.zeros(2n))), Equal.cong(Nat, Nat, z => Pk.q4(z), Pk.lenn(C3.app(Wr, T.zeros(2n))), 32768n, eLen))
  +h1 = Equal.trans(Bool, Nat.is_lt(Nat.add(Q, Pk.lenn(CC.wl(C3.app(Wr, T.zeros(2n))))), Arr.AR.P2(D)), Nat.is_lt(Nat.add(Q, 8192n), Arr.AR.P2(D)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(Q, z), Arr.AR.P2(D)), Pk.lenn(CC.wl(C3.app(Wr, T.zeros(2n)))), 8192n, hn), hQ)
  +h2 = Equal.trans(Bool, Nat.is_lt(Pk.lenn(CC.wl(C3.app(Wr, T.zeros(2n)))), 1n+Arr.AR.P2(13n)), Nat.is_lt(8192n, 1n+Arr.AR.P2(13n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+Arr.AR.P2(13n)), Pk.lenn(CC.wl(C3.app(Wr, T.zeros(2n)))), 8192n, hn), {==})
  +core = C4.CSF(D, h32, 13n, {==}, CC.W4(z0, z1, w0, w1), CC.wl(C3.app(Wr, T.zeros(2n))), Pk.packr(D, Pr), Pk.packr.perf(D, Pr), Pk.Zt(13n), Pk.Zt.perf(13n), (off >> 2n : U32), Q, hq, U32.shln(Pk.c4(2n), 3n), hn, h1, h2)
  +ecw = Equal.trans(List<&2, U32>, C4.cwl(CC.wl(C3.app(Wr, T.zeros(2n))), CC.W4(z0, z1, w0, w1), U32.shln(1, 16n), U32.shln(1, 16n)), CC.wl(C3.app(Con{w0, Con{w1, Wr}}, T.zeros(2n))), CC.wl(Con{w0, Con{w1, Wr}}), C4.CW2(C3.app(Wr, T.zeros(2n)), z0, z1, w0, w1, hxU), C4.WLP(Con{w0, Con{w1, Wr}}, T.zeros(2n), hxW, {==}))
  +d1 = Equal.cong(List<&2, U32>, Tar.Gc, z => Tar.Gc{Arr.AR.toArr(S), Arr.AR.toArr(CC.pw(13n, z, Pk.Zt(13n), 0n))}, C4.cwl(CC.wl(C3.app(Wr, T.zeros(2n))), CC.W4(z0, z1, w0, w1), U32.shln(1, 16n), U32.shln(1, 16n)), CC.wl(Con{w0, Con{w1, Wr}}), ecw)
  +c1 = Equal.cong(U32, Tar.Gc, z => Tar.carry_go(Arr.AR.toArr(S), off, Arr.AR.toArr(Pk.Zt(13n)), U32.is_eq(z, 0)), U32.and(off, 3), Pk.c4(2n), hA)
  +c2 = Equal.cong(U32, Tar.Gc, z => Tar.cs_first(Array.get(U32, Arr.AR.toArr(S), (off >> 2n : U32)), Arr.AR.toArr(Pk.Zt(13n)), (off >> 2n : U32), U32.shln(z, 3n)), U32.and(off, 3), Pk.c4(2n), hA)
  %Equal.sym(Arr.D.BT, Pk.packr(D, Lk.rev_onto(Con{w0, Con{w1, Wr}}, Con{z1, Con{z0, Pr}})), S, eS) : {Tar.carry_copy(Arr.AR.toArr(_), off, Arr.AR.toArr(Pk.Zt(13n))) == Tar.Gc{Arr.AR.toArr(_), Arr.AR.toArr(Pk.packr(13n, Lk.rev_onto(Con{w0, Con{w1, Wr}}, [])))} : Tar.Gc}
  %Equal.sym(Arr.D.BT, Pk.packr(13n, Lk.rev_onto(Con{w0, Con{w1, Wr}}, [])), T13, eT) : {Tar.carry_copy(Arr.AR.toArr(S), off, Arr.AR.toArr(Pk.Zt(13n))) == Tar.Gc{Arr.AR.toArr(S), Arr.AR.toArr(_)} : Tar.Gc}
  Equal.trans(Tar.Gc, Tar.carry_go(Arr.AR.toArr(S), off, Arr.AR.toArr(Pk.Zt(13n)), U32.is_eq(U32.and(off, 3), 0)), Tar.carry_go(Arr.AR.toArr(S), off, Arr.AR.toArr(Pk.Zt(13n)), U32.is_eq(Pk.c4(2n), 0)), Tar.Gc{Arr.AR.toArr(S), Arr.AR.toArr(T13)}, c1,
    Equal.trans(Tar.Gc, Tar.cs_first(Array.get(U32, Arr.AR.toArr(S), (off >> 2n : U32)), Arr.AR.toArr(Pk.Zt(13n)), (off >> 2n : U32), U32.shln(U32.and(off, 3), 3n)), Tar.cs_first(Array.get(U32, Arr.AR.toArr(S), (off >> 2n : U32)), Arr.AR.toArr(Pk.Zt(13n)), (off >> 2n : U32), U32.shln(Pk.c4(2n), 3n)), Tar.Gc{Arr.AR.toArr(S), Arr.AR.toArr(T13)}, c2,
      Equal.trans(Tar.Gc, Tar.cs_first(Array.get(U32, Arr.AR.toArr(S), (off >> 2n : U32)), Arr.AR.toArr(Pk.Zt(13n)), (off >> 2n : U32), U32.shln(Pk.c4(2n), 3n)), Tar.Gc{Arr.AR.toArr(S), Arr.AR.toArr(CC.pw(13n, C4.cwl(CC.wl(C3.app(Wr, T.zeros(2n))), CC.W4(z0, z1, w0, w1), U32.shln(1, 16n), U32.shln(1, 16n)), Pk.Zt(13n), 0n))}, Tar.Gc{Arr.AR.toArr(S), Arr.AR.toArr(T13)}, core, d1)))

# A shift of 3 bytes
def UN3(+D: Nat, +hd: {Nat.is_lt(D, 30n) == True{} : Bool}, +z0: U32, +z1: U32, +z2: U32, +Pr: List<&2, U32>, +w0: U32, +Wr: List<&2, U32>, +Q: Nat, +off: U32, +hW: {Pk.lenn(Con{w0, Wr}) == 32768n : Nat}, +hL: {Pk.lenn(Pr) == Nat.double(Nat.double(Q)) : Nat}, +hq: {U32.to_nat((off >> 2n : U32)) == Q : Nat}, +hA: {U32.and(off, 3) == Pk.c4(3n) : U32}, +hQ: {Nat.is_lt(Nat.add(Q, 8192n), Arr.AR.P2(D)) == True{} : Bool}, +hbB: {Nat.is_lt(3n+Pk.lenn(Lk.rev_onto(Con{w0, Wr}, Con{z2, Con{z1, Con{z0, Pr}}})), Lk.Bd(D)) == True{} : Bool}) -> {Tar.carry_copy(Arr.AR.toArr(Pk.packr(D, Lk.rev_onto(Con{w0, Wr}, Con{z2, Con{z1, Con{z0, Pr}}}))), off, Arr.AR.toArr(Pk.Zt(13n))) == Tar.Gc{Arr.AR.toArr(Pk.packr(D, Lk.rev_onto(Con{w0, Wr}, Con{z2, Con{z1, Con{z0, Pr}}}))), Arr.AR.toArr(Pk.packr(13n, Lk.rev_onto(Con{w0, Wr}, [])))} : Tar.Gc}:
  +hxW = Equal.trans(Nat, Pk.r4(Pk.lenn(Con{w0, Wr})), Pk.r4(32768n), 0n, Equal.cong(Nat, Nat, z => Pk.r4(z), Pk.lenn(Con{w0, Wr}), 32768n, hW), {==})
  +eL0 = Equal.trans(Nat, Pk.lenn(Lk.rev_onto(Con{w0, Wr}, [])), Nat.add(Pk.lenn(Con{w0, Wr}), 0n), 32768n, CC.LR(Con{w0, Wr}, []), Equal.trans(Nat, Nat.add(Pk.lenn(Con{w0, Wr}), 0n), Pk.lenn(Con{w0, Wr}), 32768n, Arr.C4.Nat.add_zero(Pk.lenn(Con{w0, Wr})), hW))
  +hb13 = Equal.trans(Bool, Nat.is_lt(Pk.lenn(Lk.rev_onto(Con{w0, Wr}, [])), 1n+Nat.double(Nat.double(Arr.AR.P2(13n)))), Nat.is_lt(32768n, 1n+Nat.double(Nat.double(Arr.AR.P2(13n)))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+Nat.double(Nat.double(Arr.AR.P2(13n)))), Pk.lenn(Lk.rev_onto(Con{w0, Wr}, [])), 32768n, eL0), {==})
  +T13 = CC.pw(13n, CC.wl(Con{w0, Wr}), Pk.Zt(13n), 0n)
  +eT = CC.PW(13n, Con{w0, Wr}, [], 0n, hxW, {==}, hb13)
  +h32 = Arr.BP.lt.trans(D, 30n, 32n, hd, {==})
  +eLen = Equal.trans(Nat, Pk.lenn(C3.app(Wr, T.zeros(1n))), Nat.add(Pk.lenn(Wr), 1n), 32768n, C4.LAPP(Wr, T.zeros(1n)), Equal.trans(Nat, Nat.add(Pk.lenn(Wr), 1n), Nat.add(1n, Pk.lenn(Wr)), 32768n, Arr.C4.Nat.add_comm(Pk.lenn(Wr), 1n), hW))
  +hxU = Equal.trans(Nat, Pk.r4(Pk.lenn(C3.app(Wr, T.zeros(1n)))), Pk.r4(32768n), 0n, Equal.cong(Nat, Nat, z => Pk.r4(z), Pk.lenn(C3.app(Wr, T.zeros(1n))), 32768n, eLen), {==})
  +X = Pk.lenn(Lk.rev_onto(Con{w0, Wr}, Con{z2, Con{z1, Con{z0, Pr}}}))
  +eLU = Equal.trans(Nat, Pk.lenn(Lk.rev_onto(C3.app(Con{w0, Wr}, T.zeros(1n)), Con{z2, Con{z1, Con{z0, Pr}}})), Pk.lenn(Lk.rev_onto(T.zeros(1n), Lk.rev_onto(Con{w0, Wr}, Con{z2, Con{z1, Con{z0, Pr}}}))), Nat.add(Pk.lenn(T.zeros(1n)), X), Equal.cong(List<&2, U32>, Nat, z => Pk.lenn(z), Lk.rev_onto(C3.app(Con{w0, Wr}, T.zeros(1n)), Con{z2, Con{z1, Con{z0, Pr}}}), Lk.rev_onto(T.zeros(1n), Lk.rev_onto(Con{w0, Wr}, Con{z2, Con{z1, Con{z0, Pr}}})), Equal.sym(List<&2, U32>, Lk.rev_onto(T.zeros(1n), Lk.rev_onto(Con{w0, Wr}, Con{z2, Con{z1, Con{z0, Pr}}})), Lk.rev_onto(C3.app(Con{w0, Wr}, T.zeros(1n)), Con{z2, Con{z1, Con{z0, Pr}}}), C4.RA(Con{w0, Wr}, T.zeros(1n), Con{z2, Con{z1, Con{z0, Pr}}}))), CC.LR(T.zeros(1n), Lk.rev_onto(Con{w0, Wr}, Con{z2, Con{z1, Con{z0, Pr}}})))
  +hbU = Equal.trans(Bool, Nat.is_lt(Pk.lenn(Lk.rev_onto(C3.app(Con{w0, Wr}, T.zeros(1n)), Con{z2, Con{z1, Con{z0, Pr}}})), 1n+Lk.Bd(D)), Nat.is_lt(Nat.add(Pk.lenn(T.zeros(1n)), X), 1n+Lk.Bd(D)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+Lk.Bd(D)), Pk.lenn(Lk.rev_onto(C3.app(Con{w0, Wr}, T.zeros(1n)), Con{z2, Con{z1, Con{z0, Pr}}})), Nat.add(Pk.lenn(T.zeros(1n)), X), eLU), LTN(3n, X, Lk.Bd(D), hbB))
  +S = CC.pw(D, CC.wl(Con{z0, Con{z1, Con{z2, Con{w0, C3.app(Wr, T.zeros(1n))}}}}), Pk.packr(D, Pr), Q)
  +eS = Equal.trans(Arr.D.BT, Pk.packr(D, Lk.rev_onto(Con{w0, Wr}, Con{z2, Con{z1, Con{z0, Pr}}})), Pk.packr(D, Lk.rev_onto(T.zeros(1n), Lk.rev_onto(Con{w0, Wr}, Con{z2, Con{z1, Con{z0, Pr}}}))), S, Equal.sym(Arr.D.BT, Pk.packr(D, Lk.rev_onto(T.zeros(1n), Lk.rev_onto(Con{w0, Wr}, Con{z2, Con{z1, Con{z0, Pr}}}))), Pk.packr(D, Lk.rev_onto(Con{w0, Wr}, Con{z2, Con{z1, Con{z0, Pr}}})), AW.zr(D, 1n, Lk.rev_onto(Con{w0, Wr}, Con{z2, Con{z1, Con{z0, Pr}}}))),
    Equal.trans(Arr.D.BT, Pk.packr(D, Lk.rev_onto(T.zeros(1n), Lk.rev_onto(Con{w0, Wr}, Con{z2, Con{z1, Con{z0, Pr}}}))), Pk.packr(D, Lk.rev_onto(C3.app(Con{w0, Wr}, T.zeros(1n)), Con{z2, Con{z1, Con{z0, Pr}}})), S, Equal.cong(List<&2, U32>, Arr.D.BT, z => Pk.packr(D, z), Lk.rev_onto(T.zeros(1n), Lk.rev_onto(Con{w0, Wr}, Con{z2, Con{z1, Con{z0, Pr}}})), Lk.rev_onto(C3.app(Con{w0, Wr}, T.zeros(1n)), Con{z2, Con{z1, Con{z0, Pr}}}), C4.RA(Con{w0, Wr}, T.zeros(1n), Con{z2, Con{z1, Con{z0, Pr}}})), CC.PW(D, Con{z0, Con{z1, Con{z2, Con{w0, C3.app(Wr, T.zeros(1n))}}}}, Pr, Q, hxU, hL, hbU)))
  +hn = Equal.trans(Nat, Pk.lenn(CC.wl(C3.app(Wr, T.zeros(1n)))), Pk.q4(Pk.lenn(C3.app(Wr, T.zeros(1n)))), 8192n, CC.wl.len(C3.app(Wr, T.zeros(1n))), Equal.cong(Nat, Nat, z => Pk.q4(z), Pk.lenn(C3.app(Wr, T.zeros(1n))), 32768n, eLen))
  +h1 = Equal.trans(Bool, Nat.is_lt(Nat.add(Q, Pk.lenn(CC.wl(C3.app(Wr, T.zeros(1n))))), Arr.AR.P2(D)), Nat.is_lt(Nat.add(Q, 8192n), Arr.AR.P2(D)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(Q, z), Arr.AR.P2(D)), Pk.lenn(CC.wl(C3.app(Wr, T.zeros(1n)))), 8192n, hn), hQ)
  +h2 = Equal.trans(Bool, Nat.is_lt(Pk.lenn(CC.wl(C3.app(Wr, T.zeros(1n)))), 1n+Arr.AR.P2(13n)), Nat.is_lt(8192n, 1n+Arr.AR.P2(13n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+Arr.AR.P2(13n)), Pk.lenn(CC.wl(C3.app(Wr, T.zeros(1n)))), 8192n, hn), {==})
  +core = C4.CSF(D, h32, 13n, {==}, CC.W4(z0, z1, z2, w0), CC.wl(C3.app(Wr, T.zeros(1n))), Pk.packr(D, Pr), Pk.packr.perf(D, Pr), Pk.Zt(13n), Pk.Zt.perf(13n), (off >> 2n : U32), Q, hq, U32.shln(Pk.c4(3n), 3n), hn, h1, h2)
  +ecw = Equal.trans(List<&2, U32>, C4.cwl(CC.wl(C3.app(Wr, T.zeros(1n))), CC.W4(z0, z1, z2, w0), U32.shln(1, 24n), U32.shln(1, 8n)), CC.wl(C3.app(Con{w0, Wr}, T.zeros(1n))), CC.wl(Con{w0, Wr}), C4.CW3(C3.app(Wr, T.zeros(1n)), z0, z1, z2, w0, hxU), C4.WLP(Con{w0, Wr}, T.zeros(1n), hxW, {==}))
  +d1 = Equal.cong(List<&2, U32>, Tar.Gc, z => Tar.Gc{Arr.AR.toArr(S), Arr.AR.toArr(CC.pw(13n, z, Pk.Zt(13n), 0n))}, C4.cwl(CC.wl(C3.app(Wr, T.zeros(1n))), CC.W4(z0, z1, z2, w0), U32.shln(1, 24n), U32.shln(1, 8n)), CC.wl(Con{w0, Wr}), ecw)
  +c1 = Equal.cong(U32, Tar.Gc, z => Tar.carry_go(Arr.AR.toArr(S), off, Arr.AR.toArr(Pk.Zt(13n)), U32.is_eq(z, 0)), U32.and(off, 3), Pk.c4(3n), hA)
  +c2 = Equal.cong(U32, Tar.Gc, z => Tar.cs_first(Array.get(U32, Arr.AR.toArr(S), (off >> 2n : U32)), Arr.AR.toArr(Pk.Zt(13n)), (off >> 2n : U32), U32.shln(z, 3n)), U32.and(off, 3), Pk.c4(3n), hA)
  %Equal.sym(Arr.D.BT, Pk.packr(D, Lk.rev_onto(Con{w0, Wr}, Con{z2, Con{z1, Con{z0, Pr}}})), S, eS) : {Tar.carry_copy(Arr.AR.toArr(_), off, Arr.AR.toArr(Pk.Zt(13n))) == Tar.Gc{Arr.AR.toArr(_), Arr.AR.toArr(Pk.packr(13n, Lk.rev_onto(Con{w0, Wr}, [])))} : Tar.Gc}
  %Equal.sym(Arr.D.BT, Pk.packr(13n, Lk.rev_onto(Con{w0, Wr}, [])), T13, eT) : {Tar.carry_copy(Arr.AR.toArr(S), off, Arr.AR.toArr(Pk.Zt(13n))) == Tar.Gc{Arr.AR.toArr(S), Arr.AR.toArr(_)} : Tar.Gc}
  Equal.trans(Tar.Gc, Tar.carry_go(Arr.AR.toArr(S), off, Arr.AR.toArr(Pk.Zt(13n)), U32.is_eq(U32.and(off, 3), 0)), Tar.carry_go(Arr.AR.toArr(S), off, Arr.AR.toArr(Pk.Zt(13n)), U32.is_eq(Pk.c4(3n), 0)), Tar.Gc{Arr.AR.toArr(S), Arr.AR.toArr(T13)}, c1,
    Equal.trans(Tar.Gc, Tar.cs_first(Array.get(U32, Arr.AR.toArr(S), (off >> 2n : U32)), Arr.AR.toArr(Pk.Zt(13n)), (off >> 2n : U32), U32.shln(U32.and(off, 3), 3n)), Tar.cs_first(Array.get(U32, Arr.AR.toArr(S), (off >> 2n : U32)), Arr.AR.toArr(Pk.Zt(13n)), (off >> 2n : U32), U32.shln(Pk.c4(3n), 3n)), Tar.Gc{Arr.AR.toArr(S), Arr.AR.toArr(T13)}, c2,
      Equal.trans(Tar.Gc, Tar.cs_first(Array.get(U32, Arr.AR.toArr(S), (off >> 2n : U32)), Arr.AR.toArr(Pk.Zt(13n)), (off >> 2n : U32), U32.shln(Pk.c4(3n), 3n)), Tar.Gc{Arr.AR.toArr(S), Arr.AR.toArr(CC.pw(13n, C4.cwl(CC.wl(C3.app(Wr, T.zeros(1n))), CC.W4(z0, z1, z2, w0), U32.shln(1, 24n), U32.shln(1, 8n)), Pk.Zt(13n), 0n))}, Tar.Gc{Arr.AR.toArr(S), Arr.AR.toArr(T13)}, core, d1)))

def DP1(P: List<&2, U32>, Wo: List<&2, U32>, +D: Nat, +hd: {Nat.is_lt(D, 30n) == True{} : Bool}, +Q: Nat, +off: U32, +hW: {Pk.lenn(Wo) == 32768n : Nat}, +hLs: {1n+Nat.double(Nat.double(Q)) == Pk.lenn(P) : Nat}, +hq: {U32.to_nat((off >> 2n : U32)) == Q : Nat}, +hA: {U32.and(off, 3) == Pk.c4(1n) : U32}, +hQ: {Nat.is_lt(Nat.add(Q, 8192n), Arr.AR.P2(D)) == True{} : Bool}, +hbB: {Nat.is_lt(3n+Pk.lenn(Lk.rev_onto(Wo, P)), Lk.Bd(D)) == True{} : Bool}) -> {Tar.carry_copy(Arr.AR.toArr(Pk.packr(D, Lk.rev_onto(Wo, P))), off, Arr.AR.toArr(Pk.Zt(13n))) == Tar.Gc{Arr.AR.toArr(Pk.packr(D, Lk.rev_onto(Wo, P))), Arr.AR.toArr(Pk.packr(13n, Lk.rev_onto(Wo, [])))} : Tar.Gc}:
  match P:
    case Nil{}:
      Arr.AR.nz.clash({Tar.carry_copy(Arr.AR.toArr(Pk.packr(D, Lk.rev_onto(Wo, Nil{}))), off, Arr.AR.toArr(Pk.Zt(13n))) == Tar.Gc{Arr.AR.toArr(Pk.packr(D, Lk.rev_onto(Wo, Nil{}))), Arr.AR.toArr(Pk.packr(13n, Lk.rev_onto(Wo, [])))} : Tar.Gc}, Nat.double(Nat.double(Q)), Equal.sym(Nat, 1n+Nat.double(Nat.double(Q)), 0n, hLs))
    case Con{+z0, +Pr}:
      match Wo:
        case Nil{}:
          Arr.AR.nz.clash({Tar.carry_copy(Arr.AR.toArr(Pk.packr(D, Lk.rev_onto(Nil{}, Con{z0, Pr}))), off, Arr.AR.toArr(Pk.Zt(13n))) == Tar.Gc{Arr.AR.toArr(Pk.packr(D, Lk.rev_onto(Nil{}, Con{z0, Pr}))), Arr.AR.toArr(Pk.packr(13n, Lk.rev_onto(Nil{}, [])))} : Tar.Gc}, 32767n, hW)
        case Con{+w0, +v1}:
          match v1:
            case Nil{}:
              Arr.AR.nz.clash({Tar.carry_copy(Arr.AR.toArr(Pk.packr(D, Lk.rev_onto(Con{w0, Nil{}}, Con{z0, Pr}))), off, Arr.AR.toArr(Pk.Zt(13n))) == Tar.Gc{Arr.AR.toArr(Pk.packr(D, Lk.rev_onto(Con{w0, Nil{}}, Con{z0, Pr}))), Arr.AR.toArr(Pk.packr(13n, Lk.rev_onto(Con{w0, Nil{}}, [])))} : Tar.Gc}, 32766n, Equal.cong(Nat, Nat, z => Nat.sub(z, 1n), 1n, 32768n, hW))
            case Con{+w1, +v2}:
              match v2:
                case Nil{}:
                  Arr.AR.nz.clash({Tar.carry_copy(Arr.AR.toArr(Pk.packr(D, Lk.rev_onto(Con{w0, Con{w1, Nil{}}}, Con{z0, Pr}))), off, Arr.AR.toArr(Pk.Zt(13n))) == Tar.Gc{Arr.AR.toArr(Pk.packr(D, Lk.rev_onto(Con{w0, Con{w1, Nil{}}}, Con{z0, Pr}))), Arr.AR.toArr(Pk.packr(13n, Lk.rev_onto(Con{w0, Con{w1, Nil{}}}, [])))} : Tar.Gc}, 32765n, Equal.cong(Nat, Nat, z => Nat.sub(z, 2n), 2n, 32768n, hW))
                case Con{+w2, +Wr}:
                  UN1(D, hd, z0, Pr, w0, w1, w2, Wr, Q, off, hW, Equal.sym(Nat, Nat.double(Nat.double(Q)), Pk.lenn(Pr), SUBC(1n, Nat.double(Nat.double(Q)), Pk.lenn(Pr), hLs)), hq, hA, hQ, hbB)

def DP2(P: List<&2, U32>, Wo: List<&2, U32>, +D: Nat, +hd: {Nat.is_lt(D, 30n) == True{} : Bool}, +Q: Nat, +off: U32, +hW: {Pk.lenn(Wo) == 32768n : Nat}, +hLs: {2n+Nat.double(Nat.double(Q)) == Pk.lenn(P) : Nat}, +hq: {U32.to_nat((off >> 2n : U32)) == Q : Nat}, +hA: {U32.and(off, 3) == Pk.c4(2n) : U32}, +hQ: {Nat.is_lt(Nat.add(Q, 8192n), Arr.AR.P2(D)) == True{} : Bool}, +hbB: {Nat.is_lt(3n+Pk.lenn(Lk.rev_onto(Wo, P)), Lk.Bd(D)) == True{} : Bool}) -> {Tar.carry_copy(Arr.AR.toArr(Pk.packr(D, Lk.rev_onto(Wo, P))), off, Arr.AR.toArr(Pk.Zt(13n))) == Tar.Gc{Arr.AR.toArr(Pk.packr(D, Lk.rev_onto(Wo, P))), Arr.AR.toArr(Pk.packr(13n, Lk.rev_onto(Wo, [])))} : Tar.Gc}:
  match P:
    case Nil{}:
      Arr.AR.nz.clash({Tar.carry_copy(Arr.AR.toArr(Pk.packr(D, Lk.rev_onto(Wo, Nil{}))), off, Arr.AR.toArr(Pk.Zt(13n))) == Tar.Gc{Arr.AR.toArr(Pk.packr(D, Lk.rev_onto(Wo, Nil{}))), Arr.AR.toArr(Pk.packr(13n, Lk.rev_onto(Wo, [])))} : Tar.Gc}, 1n+Nat.double(Nat.double(Q)), Equal.sym(Nat, 2n+Nat.double(Nat.double(Q)), 0n, hLs))
    case Con{+z1, +p1}:
      match p1:
        case Nil{}:
          Arr.AR.nz.clash({Tar.carry_copy(Arr.AR.toArr(Pk.packr(D, Lk.rev_onto(Wo, Con{z1, Nil{}}))), off, Arr.AR.toArr(Pk.Zt(13n))) == Tar.Gc{Arr.AR.toArr(Pk.packr(D, Lk.rev_onto(Wo, Con{z1, Nil{}}))), Arr.AR.toArr(Pk.packr(13n, Lk.rev_onto(Wo, [])))} : Tar.Gc}, Nat.double(Nat.double(Q)), Equal.sym(Nat, 1n+Nat.double(Nat.double(Q)), 0n, Equal.cong(Nat, Nat, z => Nat.sub(z, 1n), 2n+Nat.double(Nat.double(Q)), 1n, hLs)))
        case Con{+z0, +Pr}:
          match Wo:
            case Nil{}:
              Arr.AR.nz.clash({Tar.carry_copy(Arr.AR.toArr(Pk.packr(D, Lk.rev_onto(Nil{}, Con{z1, Con{z0, Pr}}))), off, Arr.AR.toArr(Pk.Zt(13n))) == Tar.Gc{Arr.AR.toArr(Pk.packr(D, Lk.rev_onto(Nil{}, Con{z1, Con{z0, Pr}}))), Arr.AR.toArr(Pk.packr(13n, Lk.rev_onto(Nil{}, [])))} : Tar.Gc}, 32767n, hW)
            case Con{+w0, +v1}:
              match v1:
                case Nil{}:
                  Arr.AR.nz.clash({Tar.carry_copy(Arr.AR.toArr(Pk.packr(D, Lk.rev_onto(Con{w0, Nil{}}, Con{z1, Con{z0, Pr}}))), off, Arr.AR.toArr(Pk.Zt(13n))) == Tar.Gc{Arr.AR.toArr(Pk.packr(D, Lk.rev_onto(Con{w0, Nil{}}, Con{z1, Con{z0, Pr}}))), Arr.AR.toArr(Pk.packr(13n, Lk.rev_onto(Con{w0, Nil{}}, [])))} : Tar.Gc}, 32766n, Equal.cong(Nat, Nat, z => Nat.sub(z, 1n), 1n, 32768n, hW))
                case Con{+w1, +Wr}:
                  UN2(D, hd, z0, z1, Pr, w0, w1, Wr, Q, off, hW, Equal.sym(Nat, Nat.double(Nat.double(Q)), Pk.lenn(Pr), SUBC(2n, Nat.double(Nat.double(Q)), Pk.lenn(Pr), hLs)), hq, hA, hQ, hbB)

def DP3(P: List<&2, U32>, Wo: List<&2, U32>, +D: Nat, +hd: {Nat.is_lt(D, 30n) == True{} : Bool}, +Q: Nat, +off: U32, +hW: {Pk.lenn(Wo) == 32768n : Nat}, +hLs: {3n+Nat.double(Nat.double(Q)) == Pk.lenn(P) : Nat}, +hq: {U32.to_nat((off >> 2n : U32)) == Q : Nat}, +hA: {U32.and(off, 3) == Pk.c4(3n) : U32}, +hQ: {Nat.is_lt(Nat.add(Q, 8192n), Arr.AR.P2(D)) == True{} : Bool}, +hbB: {Nat.is_lt(3n+Pk.lenn(Lk.rev_onto(Wo, P)), Lk.Bd(D)) == True{} : Bool}) -> {Tar.carry_copy(Arr.AR.toArr(Pk.packr(D, Lk.rev_onto(Wo, P))), off, Arr.AR.toArr(Pk.Zt(13n))) == Tar.Gc{Arr.AR.toArr(Pk.packr(D, Lk.rev_onto(Wo, P))), Arr.AR.toArr(Pk.packr(13n, Lk.rev_onto(Wo, [])))} : Tar.Gc}:
  match P:
    case Nil{}:
      Arr.AR.nz.clash({Tar.carry_copy(Arr.AR.toArr(Pk.packr(D, Lk.rev_onto(Wo, Nil{}))), off, Arr.AR.toArr(Pk.Zt(13n))) == Tar.Gc{Arr.AR.toArr(Pk.packr(D, Lk.rev_onto(Wo, Nil{}))), Arr.AR.toArr(Pk.packr(13n, Lk.rev_onto(Wo, [])))} : Tar.Gc}, 2n+Nat.double(Nat.double(Q)), Equal.sym(Nat, 3n+Nat.double(Nat.double(Q)), 0n, hLs))
    case Con{+z2, +p1}:
      match p1:
        case Nil{}:
          Arr.AR.nz.clash({Tar.carry_copy(Arr.AR.toArr(Pk.packr(D, Lk.rev_onto(Wo, Con{z2, Nil{}}))), off, Arr.AR.toArr(Pk.Zt(13n))) == Tar.Gc{Arr.AR.toArr(Pk.packr(D, Lk.rev_onto(Wo, Con{z2, Nil{}}))), Arr.AR.toArr(Pk.packr(13n, Lk.rev_onto(Wo, [])))} : Tar.Gc}, 1n+Nat.double(Nat.double(Q)), Equal.sym(Nat, 2n+Nat.double(Nat.double(Q)), 0n, Equal.cong(Nat, Nat, z => Nat.sub(z, 1n), 3n+Nat.double(Nat.double(Q)), 1n, hLs)))
        case Con{+z1, +p2}:
          match p2:
            case Nil{}:
              Arr.AR.nz.clash({Tar.carry_copy(Arr.AR.toArr(Pk.packr(D, Lk.rev_onto(Wo, Con{z2, Con{z1, Nil{}}}))), off, Arr.AR.toArr(Pk.Zt(13n))) == Tar.Gc{Arr.AR.toArr(Pk.packr(D, Lk.rev_onto(Wo, Con{z2, Con{z1, Nil{}}}))), Arr.AR.toArr(Pk.packr(13n, Lk.rev_onto(Wo, [])))} : Tar.Gc}, Nat.double(Nat.double(Q)), Equal.sym(Nat, 1n+Nat.double(Nat.double(Q)), 0n, Equal.cong(Nat, Nat, z => Nat.sub(z, 2n), 3n+Nat.double(Nat.double(Q)), 2n, hLs)))
            case Con{+z0, +Pr}:
              match Wo:
                case Nil{}:
                  Arr.AR.nz.clash({Tar.carry_copy(Arr.AR.toArr(Pk.packr(D, Lk.rev_onto(Nil{}, Con{z2, Con{z1, Con{z0, Pr}}}))), off, Arr.AR.toArr(Pk.Zt(13n))) == Tar.Gc{Arr.AR.toArr(Pk.packr(D, Lk.rev_onto(Nil{}, Con{z2, Con{z1, Con{z0, Pr}}}))), Arr.AR.toArr(Pk.packr(13n, Lk.rev_onto(Nil{}, [])))} : Tar.Gc}, 32767n, hW)
                case Con{+w0, +Wr}:
                  UN3(D, hd, z0, z1, z2, Pr, w0, Wr, Q, off, hW, Equal.sym(Nat, Nat.double(Nat.double(Q)), Pk.lenn(Pr), SUBC(3n, Nat.double(Nat.double(Q)), Pk.lenn(Pr), hLs)), hq, hA, hQ, hbB)

# by the offset's byte lane r
def DISP(r: Nat, Wo: List<&2, U32>, P: List<&2, U32>, +D: Nat, +hd: {Nat.is_lt(D, 30n) == True{} : Bool}, +Q: Nat, +off: U32, +hW: {Pk.lenn(Wo) == 32768n : Nat}, +hLr: {Nat.add(Nat.double(Nat.double(Q)), r) == Pk.lenn(P) : Nat}, +hq: {U32.to_nat((off >> 2n : U32)) == Q : Nat}, +hA: {U32.and(off, 3) == Pk.c4(r) : U32}, +hr4: {Nat.is_lt(r, 4n) == True{} : Bool}, +hQ: {Nat.is_lt(Nat.add(Q, 8192n), Arr.AR.P2(D)) == True{} : Bool}, +hbB: {Nat.is_lt(3n+Pk.lenn(Lk.rev_onto(Wo, P)), Lk.Bd(D)) == True{} : Bool}) -> {Tar.carry_copy(Arr.AR.toArr(Pk.packr(D, Lk.rev_onto(Wo, P))), off, Arr.AR.toArr(Pk.Zt(13n))) == Tar.Gc{Arr.AR.toArr(Pk.packr(D, Lk.rev_onto(Wo, P))), Arr.AR.toArr(Pk.packr(13n, Lk.rev_onto(Wo, [])))} : Tar.Gc}:
  match r:
    case 0n:
      AL(D, hd, Wo, P, Q, off, hW, Equal.trans(Nat, Pk.lenn(P), Nat.add(Nat.double(Nat.double(Q)), 0n), Nat.double(Nat.double(Q)), Equal.sym(Nat, Nat.add(Nat.double(Nat.double(Q)), 0n), Pk.lenn(P), hLr), Arr.C4.Nat.add_zero(Nat.double(Nat.double(Q)))), hq, hA, hQ, hbB)
    case 1n:
      DP1(P, Wo, D, hd, Q, off, hW, Equal.trans(Nat, 1n+Nat.double(Nat.double(Q)), Nat.add(Nat.double(Nat.double(Q)), 1n), Pk.lenn(P), Arr.C4.Nat.add_comm(1n, Nat.double(Nat.double(Q))), hLr), hq, hA, hQ, hbB)
    case 2n:
      DP2(P, Wo, D, hd, Q, off, hW, Equal.trans(Nat, 2n+Nat.double(Nat.double(Q)), Nat.add(Nat.double(Nat.double(Q)), 2n), Pk.lenn(P), Arr.C4.Nat.add_comm(2n, Nat.double(Nat.double(Q))), hLr), hq, hA, hQ, hbB)
    case 3n:
      DP3(P, Wo, D, hd, Q, off, hW, Equal.trans(Nat, 3n+Nat.double(Nat.double(Q)), Nat.add(Nat.double(Nat.double(Q)), 3n), Pk.lenn(P), Arr.C4.Nat.add_comm(3n, Nat.double(Nat.double(Q))), hLr), hq, hA, hQ, hbB)
    case 4n+(+x):
      Arr.C1.Bool.clash.ft({Tar.carry_copy(Arr.AR.toArr(Pk.packr(D, Lk.rev_onto(Wo, P))), off, Arr.AR.toArr(Pk.Zt(13n))) == Tar.Gc{Arr.AR.toArr(Pk.packr(D, Lk.rev_onto(Wo, P))), Arr.AR.toArr(Pk.packr(13n, Lk.rev_onto(Wo, [])))} : Tar.Gc}, Equal.trans(Bool, False{}, Nat.is_lt(x, 0n), True{}, Equal.sym(Bool, Nat.is_lt(x, 0n), False{}, Arr.V.Lt.no0(x)), hr4))

# D1
# --
def D1.len(+a: List<&2, U32>, +h32: {Nat.is_lt(Pk.lenn(a), 32768n) == False{} : Bool}) -> {Pk.lenn(Lk.rev_onto(R.carry(a), [])) == 32768n : Nat}:
  Equal.trans(Nat, Pk.lenn(Lk.rev_onto(R.carry(a), [])), Nat.add(Pk.lenn(R.carry(a)), 0n), 32768n, CC.LR(R.carry(a), []), Equal.trans(Nat, Nat.add(Pk.lenn(R.carry(a)), 0n), Pk.lenn(R.carry(a)), 32768n, Arr.C4.Nat.add_zero(Pk.lenn(R.carry(a))), C4.CGL(32768n, a, [], h32)))

# p - 32768 in U32 is the Nat difference, 32768n as a literal
def HO0(+p: U32, +h: {Nat.is_lt(U32.to_nat(p), 32768n) == False{} : Bool}) -> {U32.to_nat((p - 32768 : U32)) == Nat.sub(U32.to_nat(p), 32768n) : Nat}:
  +e = Pk.eq.true(U32.to_nat(32768), 32768n, {==})
  Equal.trans(Nat, U32.to_nat((p - 32768 : U32)), Nat.sub(U32.to_nat(p), U32.to_nat(32768)), Nat.sub(U32.to_nat(p), 32768n), Arr.BP.U.sub(p, 32768, Equal.trans(Bool, Nat.is_lt(U32.to_nat(p), U32.to_nat(32768)), Nat.is_lt(U32.to_nat(p), 32768n), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(p), z), U32.to_nat(32768), 32768n, e), h)), Equal.cong(Nat, Nat, z => Nat.sub(U32.to_nat(p), z), U32.to_nat(32768), 32768n, e))

# the offset is the length of what precedes the window
def HO(+p: U32, +a: List<&2, U32>, +hp: {U32.to_nat(p) == Pk.lenn(a) : Nat}, +h32: {Nat.is_lt(Pk.lenn(a), 32768n) == False{} : Bool}) -> {U32.to_nat((p - 32768 : U32)) == Pk.lenn(C4.dropn(32768n, a)) : Nat}:
  Equal.trans(Nat, U32.to_nat((p - 32768 : U32)), Nat.sub(U32.to_nat(p), 32768n), Pk.lenn(C4.dropn(32768n, a)), HO0(p, Equal.trans(Bool, Nat.is_lt(U32.to_nat(p), 32768n), Nat.is_lt(Pk.lenn(a), 32768n), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 32768n), U32.to_nat(p), Pk.lenn(a), hp), h32)),
    Equal.trans(Nat, Nat.sub(U32.to_nat(p), 32768n), Nat.sub(Pk.lenn(a), 32768n), Pk.lenn(C4.dropn(32768n, a)), Equal.cong(Nat, Nat, z => Nat.sub(z, 32768n), U32.to_nat(p), Pk.lenn(a), hp),
      Equal.trans(Nat, Nat.sub(Pk.lenn(a), 32768n), Nat.sub(Nat.add(32768n, Pk.lenn(C4.dropn(32768n, a))), 32768n), Pk.lenn(C4.dropn(32768n, a)), Equal.cong(Nat, Nat, z => Nat.sub(z, 32768n), Pk.lenn(a), Nat.add(32768n, Pk.lenn(C4.dropn(32768n, a))), Equal.sym(Nat, Nat.add(32768n, Pk.lenn(C4.dropn(32768n, a))), Pk.lenn(a), C4.DL2(32768n, a, h32))), Arr.V.Sub.add(32768n, Pk.lenn(C4.dropn(32768n, a))))))

# 3 bytes past the buffer are below Bd(D)
def HBB(+D: Nat, +a: List<&2, U32>, +hb: {Nat.is_lt(Nat.add(Pk.lenn(a), 16n), Lk.Bd(D)) == True{} : Bool}) -> {Nat.is_lt(3n+Pk.lenn(Lk.rev_onto(R.carry(a), C4.dropn(32768n, a))), Lk.Bd(D)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(3n+Pk.lenn(Lk.rev_onto(R.carry(a), C4.dropn(32768n, a))), Lk.Bd(D)), Nat.is_lt(3n+Pk.lenn(a), Lk.Bd(D)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(3n+z, Lk.Bd(D)), Pk.lenn(Lk.rev_onto(R.carry(a), C4.dropn(32768n, a))), Pk.lenn(a), Equal.cong(List<&2, U32>, Nat, z => Pk.lenn(z), Lk.rev_onto(R.carry(a), C4.dropn(32768n, a)), a, C4.CG(32768n, a, []))), LTN(13n, 3n+Pk.lenn(a), Lk.Bd(D), Equal.trans(Bool, Nat.is_lt(16n+Pk.lenn(a), Lk.Bd(D)), Nat.is_lt(Nat.add(Pk.lenn(a), 16n), Lk.Bd(D)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Lk.Bd(D)), Nat.add(16n, Pk.lenn(a)), Nat.add(Pk.lenn(a), 16n), Arr.C4.Nat.add_comm(16n, Pk.lenn(a))), hb)))

# words Q .. Q + 8192 are below 2^D
def HQB(+D: Nat, +a: List<&2, U32>, +h32: {Nat.is_lt(Pk.lenn(a), 32768n) == False{} : Bool}, +hbB: {Nat.is_lt(3n+Pk.lenn(Lk.rev_onto(R.carry(a), C4.dropn(32768n, a))), Lk.Bd(D)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Pk.q4(Pk.lenn(C4.dropn(32768n, a))), 8192n), Arr.AR.P2(D)) == True{} : Bool}:
  HQG(Arr.AR.P2(D), 8192n, Pk.q4(Pk.lenn(C4.dropn(32768n, a))), Pk.r4(Pk.lenn(C4.dropn(32768n, a))), Pk.lenn(C4.dropn(32768n, a)), Pk.lenn(R.carry(a)), Pk.lenn(Lk.rev_onto(R.carry(a), C4.dropn(32768n, a))), CC.LR(R.carry(a), C4.dropn(32768n, a)), Equal.trans(Nat, Pk.lenn(R.carry(a)), 32768n, Nat.double(Nat.double(8192n)), Equal.trans(Nat, Pk.lenn(R.carry(a)), Nat.add(0n, 32768n), 32768n, C4.CGL(32768n, a, [], h32), {==}), Pk.eq.true(32768n, Nat.double(Nat.double(8192n)), {==})), C4.QR(Pk.lenn(C4.dropn(32768n, a))), hbB)

# D1: the carry of the buffer a (most recent byte first, at least 32 KiB),
# packed at depth D, from byte p - 32768 into 13 zero levels is the 13-level
# packing of R.carry(a)
def D1(+D: Nat, +hD: {Nat.is_lt(12n, D) == True{} : Bool}, +hd: {Nat.is_lt(D, 30n) == True{} : Bool}, +a: List<&2, U32>, +p: U32, +hp: {U32.to_nat(p) == Pk.lenn(a) : Nat}, +h32: {Nat.is_lt(Pk.lenn(a), 32768n) == False{} : Bool}, +hb: {Nat.is_lt(Nat.add(Pk.lenn(a), 16n), Lk.Bd(D)) == True{} : Bool}, +ok: {T.bytes_ok(a) == True{} : Bool}) -> {Tar.carry_copy(Arr.AR.toArr(Pk.packr(D, a)), (p - 32768 : U32), Array.new(U32, 13n, 0)) == Tar.Gc{Arr.AR.toArr(Pk.packr(D, a)), Arr.AR.toArr(Pk.packr(13n, Lk.rev_onto(R.carry(a), [])))} : Tar.Gc}:
  %Equal.sym(Array<U32>, Array.new(U32, 13n, 0), Arr.AR.toArr(Pk.Zt(13n)), Pk.Zt.new(13n)) : {Tar.carry_copy(Arr.AR.toArr(Pk.packr(D, a)), (p - 32768 : U32), _) == Tar.Gc{Arr.AR.toArr(Pk.packr(D, a)), Arr.AR.toArr(Pk.packr(13n, Lk.rev_onto(R.carry(a), [])))} : Tar.Gc}
  %C4.CG(32768n, a, []) : {Tar.carry_copy(Arr.AR.toArr(Pk.packr(D, _)), (p - 32768 : U32), Arr.AR.toArr(Pk.Zt(13n))) == Tar.Gc{Arr.AR.toArr(Pk.packr(D, _)), Arr.AR.toArr(Pk.packr(13n, Lk.rev_onto(R.carry(a), [])))} : Tar.Gc}
  DISP(Pk.r4(Pk.lenn(C4.dropn(32768n, a))), R.carry(a), C4.dropn(32768n, a), D, hd, Pk.q4(Pk.lenn(C4.dropn(32768n, a))), (p - 32768 : U32), C4.CGL(32768n, a, [], h32), C4.QR(Pk.lenn(C4.dropn(32768n, a))),
    Equal.trans(Nat, U32.to_nat(U32.shrn((p - 32768 : U32), 2n)), Pk.q4(U32.to_nat((p - 32768 : U32))), Pk.q4(Pk.lenn(C4.dropn(32768n, a))), Pk.idx.q((p - 32768 : U32)), Equal.cong(Nat, Nat, z => Pk.q4(z), U32.to_nat((p - 32768 : U32)), Pk.lenn(C4.dropn(32768n, a)), HO(p, a, hp, h32))),
    Equal.trans(U32, U32.and((p - 32768 : U32), 3), Pk.c4(Pk.r4(U32.to_nat((p - 32768 : U32)))), Pk.c4(Pk.r4(Pk.lenn(C4.dropn(32768n, a)))), Pk.idx.r((p - 32768 : U32)), Equal.cong(Nat, U32, z => Pk.c4(Pk.r4(z)), U32.to_nat((p - 32768 : U32)), Pk.lenn(C4.dropn(32768n, a)), HO(p, a, hp, h32))),
    Pk.r4.lt(Pk.lenn(C4.dropn(32768n, a))), HQB(D, a, h32, HBB(D, a, hb)), HBB(D, a, hb))
