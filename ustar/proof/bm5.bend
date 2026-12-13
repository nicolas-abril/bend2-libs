# The metadata members' archive, part 5 (proof/bm5): the law archive.
# The packed archive reads back as its bytes (bm4's UPA), so read_head
# applies at every member's offset, and head_len (bm3) gives the offset
# past its head: bm2's RDS is built member by member (RDSB) and bm2's
# TARX gives the archive law (ARC, over MDUP's copy).
import Base
import ../ustar.bend as Ustar
import ../hdr.bend as Hd
import ../tar.bend as T
import ../../u64/u64.bend as U64
import ../../byte-words/lists.bend as BL
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/nat.bend as Nt
import ./tar5.bend as T5
import ./sz.bend as SZ
import ./bm1.bend as M1
import ./bm2.bend as M2
import ./bm3.bend as M3
import ./bm4.bend as M4
import ./bh2.bend as BH2
import ./bh16.bend as RH

# RDS, member by member: xs is the archive (bytes, at most 1 GiB) packed
# at depth d with room, pre ++ tarball(mup c) its suffix at off
def RDSB(c: List<&2, M1.Mm>, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}, +hN: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool},
    +hbx: {BL.bytes(xs) == xs : List<&2, U32>}, +big: {BL.large(xs) == True{} : Bool},
    +pre: List<&2, U32>, +off: U32, +Q: Nat, +hx: {xs == BL.app(pre, T.tarball(M1.mup(c))) : List<&2, U32>}, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +hQ: {Nat.double(Nat.double(Q)) == Pk.lenn(pre) : Nat},
    +N: Nat, +eN: {1n+Lk.Bd(14n) == N : Nat}, +ok: {T.mmembers_okn(N, M1.mup(c)) == True{} : Bool}) -> M2.RDS(c, d, xs, n, pre, off):
  match c:
    case Nil{}:
      Unit{}
    case Con{M1.Mm{+h, +data}, +t}:
      +H = T.sized(h, data)
      +okh = M1.MM.h(N, h, data, t, ok)
      +okt = M1.MM.t(N, h, data, t, ok)
      +okH = M1.HOK(N, h, data, okh)
      +o = (off + Hd.head_len(H) - 512 : U32)
      +Hb = M2.HB(h, data)
      +sz = U64.low(T.size_of(data))
      +PD = BL.zeros(U32.to_nat(Ustar.pad32(sz)))
      +DP = BL.app(data, PD)
      +MB = T.mbytes(h, data)
      +Rt = T.tarball(M1.mup(t))
      +RS = BL.app(DP, Rt)
      +pre2 = BL.app(pre, Hb)
      +L = Pk.lenn(pre)
      +B = Lk.Bd(d)
      +HBl = Pk.lenn(Hb)
      # e1: read_head over the archive's bytes
      +hxH = Equal.trans(List<&2, U32>, xs, BL.app(pre, BL.app(BL.app(Hb, DP), Rt)), BL.app(pre, BL.app(Hb, RS)), hx, Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(pre, l), BL.app(BL.app(Hb, DP), Rt), BL.app(Hb, RS), Lk.app.assoc(Hb, DP, Rt)))
      +eUx = Equal.trans(List<&2, U32>, BL.unpack(M2.PA(d, xs), n), BL.bytes(xs), xs, M4.UPA(d, hd, xs, hl, n, hn), hbx)
      +hxu = Equal.trans(List<&2, U32>, BL.unpack(M2.PA(d, xs), n), xs, BL.app(pre, BL.app(Hb, RS)), eUx, hxH)
      +bigu = Equal.trans(Bool, BL.large(BL.unpack(M2.PA(d, xs), n)), BL.large(xs), True{}, Equal.cong(List<&2, U32>, Bool, l => BL.large(l), BL.unpack(M2.PA(d, xs), n), xs, eUx), big)
      +e1 = Equal.trans(Ustar.Hdr, Ustar.header_at_x(M2.PA(d, xs), off, n), Ustar.Hdr{M2.PA(d, xs), T.mh_path(H), T.mh_size(H), T.mh_kind(H), o, False{}}, Ustar.Hdr{M2.PA(d, xs), T.mh_path(h), T.size_of(data), T.mh_kind(h), o, False{}}, RH.RDHD(M2.PA(d, xs), n, pre, H, RS, hxu, bigu, off, hoff, Q, hQ, N, eN, okH), M4.SZD(h, data, M2.PA(d, xs), o))
      # e2..e4: head_len
      +hxP = Equal.trans(List<&2, U32>, xs, BL.app(pre, BL.app(Hb, RS)), BL.app(pre2, RS), hxH, Equal.sym(List<&2, U32>, BL.app(pre2, RS), BL.app(pre, BL.app(Hb, RS)), Lk.app.assoc(pre, Hb, RS)))
      +hp2 = Nt.pref.lt(Pk.lenn(xs), Pk.lenn(pre2), Pk.lenn(RS), B, Lk.lenx(xs, pre2, RS, hxP), hN)
      +hB = Nt.lt.sub(Nat.add(L, HBl), Pk.lenn(pre2), B, Equal.sym(Nat, Pk.lenn(pre2), Nat.add(L, HBl), Lk.lenn.app(pre, Hb)), hp2)
      +K = HBl
      +cc = U32.is_eq(Ustar.slen(Hd.recs(H), 0), 0)
      +m = Ustar.slen(Hd.recs(H), 0)
      +eK = M3.HBL(H, BH2.HLEN(H, N, eN, okH))
      +eQ = Equal.trans(Nat, K, U32.to_nat(Hd.head_len(H)), M3.HLn(cc, m), Equal.sym(Nat, U32.to_nat(Hd.head_len(H)), K, eK), M3.HL.h(H, N, eN, okH))
      +e3 = Equal.trans(Nat, Nat.double(Nat.double(Pk.q4(K))), Nat.double(Nat.double(Pk.q4(M3.HLn(cc, m)))), K, Equal.cong(Nat, Nat, z => Nat.double(Nat.double(Pk.q4(z))), K, M3.HLn(cc, m), eQ),
        Equal.trans(Nat, Nat.double(Nat.double(Pk.q4(M3.HLn(cc, m)))), M3.HLn(cc, m), K, M3.HL4(cc, m), Equal.sym(Nat, K, M3.HLn(cc, m), eQ)))
      +e4 = Equal.trans(Nat, Nat.add(512n, Nat.sub(K, 512n)), Nat.add(512n, Nat.sub(M3.HLn(cc, m), 512n)), K, Equal.cong(Nat, Nat, z => Nat.add(512n, Nat.sub(z, 512n)), K, M3.HLn(cc, m), eQ),
        Equal.trans(Nat, Nat.add(512n, Nat.sub(M3.HLn(cc, m), 512n)), M3.HLn(cc, m), K, M3.HL5(cc, m), Equal.sym(Nat, K, M3.HLn(cc, m), eQ)))
      +e2 = M3.OFS(d, h2, off, Hd.head_len(H), L, K, hoff, eK, e4, hB)
      # the next member's offset (as bm2's WALKX)
      +ld = Pk.lenn(data)
      +lp = Pk.lenn(PD)
      +Y = Nat.add(ld, lp)
      +elp = Equal.sym(Nat, lp, U32.to_nat(Ustar.pad32(sz)), Lk.lenn.zeros(U32.to_nat(Ustar.pad32(sz))))
      +eMB = Equal.trans(Nat, Pk.lenn(BL.app(Hb, DP)), Nat.add(HBl, Pk.lenn(DP)), Nat.add(HBl, Y), Lk.lenn.app(Hb, DP), Equal.cong(Nat, Nat, z => Nat.add(HBl, z), Pk.lenn(DP), Y, Lk.lenn.app(data, PD)))
      +pre1 = BL.app(pre, MB)
      +hx1 = Equal.trans(List<&2, U32>, xs, BL.app(pre, BL.app(MB, Rt)), BL.app(pre1, Rt), hx, Equal.sym(List<&2, U32>, BL.app(pre1, Rt), BL.app(pre, BL.app(MB, Rt)), Lk.app.assoc(pre, MB, Rt)))
      +lpre1 = Equal.trans(Nat, Pk.lenn(pre1), Nat.add(L, Pk.lenn(MB)), Nat.add(L, Nat.add(HBl, Y)), Lk.lenn.app(pre, MB), Equal.cong(Nat, Nat, z => Nat.add(L, z), Pk.lenn(MB), Nat.add(HBl, Y), eMB))
      +hp1 = Nt.pref.lt(Pk.lenn(xs), Pk.lenn(pre1), Pk.lenn(Rt), B, Lk.lenx(xs, pre1, Rt, hx1), hN)
      +S1 = Nat.add(L, HBl)
      +S2 = Nat.add(S1, ld)
      +S3 = Nat.add(S2, lp)
      +e3s = Equal.trans(Nat, S3, Nat.add(S1, Y), Nat.add(L, Nat.add(HBl, Y)), Arr.C4.Nat.add_assoc(S1, ld, lp), Arr.C4.Nat.add_assoc(L, HBl, Y))
      +e3p = Equal.trans(Nat, S3, Nat.add(L, Nat.add(HBl, Y)), Pk.lenn(pre1), e3s, Equal.sym(Nat, Pk.lenn(pre1), Nat.add(L, Nat.add(HBl, Y)), lpre1))
      +hS3 = Nt.lt.sub(S3, Pk.lenn(pre1), B, e3p, hp1)
      +hS2 = Nt.ltB(S2, S3, B, Nt.le.addr(S2, lp), hS3)
      +hld = Nt.ltB(ld, S2, B, Lk.le.addl(S1, ld), hS2)
      +hz = SZ.SO32(data, d, h2, hld)
      +hsz = Equal.trans(Nat, U32.to_nat(sz), U32.to_nat(U64.low(U64.from_u32(BL.len(data)))), ld, Equal.cong(U64.U64, Nat, s => U32.to_nat(U64.low(s)), T.size_of(data), U64.from_u32(BL.len(data)), hz), Lk.len.vd(data, d, h2, hld))
      +u2 = Lk.uadd(d, h2, (o + 512 : U32), sz, S1, ld, e2, hsz, hS2)
      +u3 = Lk.uadd(d, h2, (o + 512 + sz : U32), Ustar.pad32(sz), S2, lp, u2, elp, hS3)
      +nx = (o + 512 + sz + Ustar.pad32(sz) : U32)
      +hoff1 = Equal.trans(Nat, U32.to_nat(nx), S3, Pk.lenn(pre1), u3, e3p)
      +Xp = Nat.add(U32.to_nat(sz), U32.to_nat(Ustar.pad32(sz)))
      +eXp = Nt.uaeq(sz, Ustar.pad32(sz), ld, lp, hsz, elp)
      +q1 = Pk.q4(HBl)
      +q2 = Pk.q4(Xp)
      +Q1 = Nat.add(Q, Nat.add(q1, q2))
      +k1 = Equal.cong(Nat, Nat, z => Nat.add(z, Nat.double(Nat.double(q2))), Nat.double(Nat.double(q1)), HBl, e3)
      +k2 = Equal.cong(Nat, Nat, z => Nat.add(HBl, z), Nat.double(Nat.double(q2)), Y, Equal.trans(Nat, Nat.double(Nat.double(q2)), Xp, Y, T5.PADq(sz), eXp))
      +k3 = Equal.trans(Nat, Nat.double(Nat.double(Nat.add(q1, q2))), Nat.add(Nat.double(Nat.double(q1)), Nat.double(Nat.double(q2))), Nat.add(HBl, Y), Nt.DDA(q1, q2), Equal.trans(Nat, Nat.add(Nat.double(Nat.double(q1)), Nat.double(Nat.double(q2))), Nat.add(HBl, Nat.double(Nat.double(q2))), Nat.add(HBl, Y), k1, k2))
      +hQ1 = Equal.trans(Nat, Nat.double(Nat.double(Q1)), Nat.add(Nat.double(Nat.double(Q)), Nat.double(Nat.double(Nat.add(q1, q2)))), Pk.lenn(pre1), Nt.DDA(Q, Nat.add(q1, q2)),
        Equal.trans(Nat, Nat.add(Nat.double(Nat.double(Q)), Nat.double(Nat.double(Nat.add(q1, q2)))), Nat.add(L, Nat.double(Nat.double(Nat.add(q1, q2)))), Pk.lenn(pre1), Equal.cong(Nat, Nat, z => Nat.add(z, Nat.double(Nat.double(Nat.add(q1, q2)))), Nat.double(Nat.double(Q)), L, hQ),
          Equal.trans(Nat, Nat.add(L, Nat.double(Nat.double(Nat.add(q1, q2)))), Nat.add(L, Nat.add(HBl, Y)), Pk.lenn(pre1), Equal.cong(Nat, Nat, z => Nat.add(L, z), Nat.double(Nat.double(Nat.add(q1, q2))), Nat.add(HBl, Y), k3), Equal.sym(Nat, Pk.lenn(pre1), Nat.add(L, Nat.add(HBl, Y)), lpre1))))
      ((e1, (e2, (e3, e4))), RDSB(t, d, hd, h2, xs, hl, n, hn, hN, hbx, big, pre1, nx, Q1, hx1, hoff1, hQ1, N, eN, okt))

# The archive law
# ---------------

# at pack_sized's depth (as bm2's TARX.d), for a K with 2^(1 + K) the
# large bound
def ARC.d(+c: List<&2, M1.Mm>, +K: Nat, +hK1: {Nat.is_lt(1n+K, 32n) == True{} : Bool}, +hq: {BL.pow2(30n) == BL.pow2(1n+K) : U32}, +hK2: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +h1023: {Nat.is_lt(1023n, Arr.AR.P2(1n+K)) == True{} : Bool}, +N: Nat, +eN: {1n+Lk.Bd(14n) == N : Nat}, +ok: {T.mmembers_okn(N, M1.mup(c)) == True{} : Bool}, +big: {BL.large(T.tarball(M1.mup(c))) == True{} : Bool}, +hbx: {BL.bytes(T.tarball(M1.mup(c))) == T.tarball(M1.mup(c)) : List<&2, U32>}) -> {T.xunarchive(T.tarball(M1.mup(c))) == T.names(M1.mup(c)) : List<&1, T.NMember>}:
  +xs = T.tarball(M1.mup(c))
  +hM0 = Lk.M1024(K, Pk.lenn(xs), Lk.large.bd(K, hK1, hq, hK2, xs, big), h1023)
  +hB = Nt.WKN(Pk.lenn(xs), 20n, 1024n, Lk.Bd(K), {==}, hM0)
  +D = Lk.DZ(xs)
  +hd = Lk.DZ.e(xs, K, hK2, hB)
  +h2 = Lk.DZ.e2(xs, K, hK2, hB)
  +room = Lk.DZ.room(xs, K, hK2, hB)
  +hl = Arr.V.Lt.mono(Pk.lenn(Lk.rev_onto(xs, [])), 16n, Lk.Bd(D), room)
  +hN = Nt.lt.sub(1n+Pk.lenn(xs), 1n+Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(D), Equal.cong(Nat, Nat, z => 1n+z, Pk.lenn(xs), Pk.lenn(Lk.rev_onto(xs, [])), Equal.sym(Nat, Pk.lenn(Lk.rev_onto(xs, [])), Pk.lenn(xs), Lk.ro.len0(xs))), Nt.ab.s(Pk.lenn(Lk.rev_onto(xs, [])), 15n, Lk.Bd(D), room))
  +hn = Lk.len.vd(xs, D, h2, Pk.lt.pred(Pk.lenn(xs), Lk.Bd(D), hN))
  M2.TARX(c, N, ok, big, RDSB(c, D, hd, h2, xs, hl, BL.len(xs), hn, hN, hbx, big, [], 0, 0n, {==}, {==}, {==}, N, eN, ok))

def ARC.c(-ms: List<&1, T.Member>, r: Sigma<&2, &2, List<&2, M1.Mm>, c => {M1.mup(c) == ms : List<&1, T.Member>}>, +N: Nat, +eN: {1n+Lk.Bd(14n) == N : Nat}, +ok: {T.mmembers_okn(N, ms) == True{} : Bool}, +big: {BL.large(T.tarball(ms)) == True{} : Bool}) -> {T.xunarchive(T.tarball(ms)) == T.names(ms) : List<&1, T.NMember>}:
  match r:
    case (+c, +ec):
      +ok2 = Equal.trans(Bool, T.mmembers_okn(N, M1.mup(c)), T.mmembers_okn(N, ms), True{}, Equal.cong(List<&1, T.Member>, Bool, l => T.mmembers_okn(N, l), M1.mup(c), ms, ec), ok)
      +big2 = Equal.trans(Bool, BL.large(T.tarball(M1.mup(c))), BL.large(T.tarball(ms)), True{}, Equal.cong(List<&1, T.Member>, Bool, l => BL.large(T.tarball(l)), M1.mup(c), ms, ec), big)
      +hbx = M1.ARB(c, N, eN, M4.HOKS(c, N, eN, ok2), ok2)
      +E = ARC.d(c, 29n, {==}, {==}, {==}, Nt.H1023(13n, 29n, 10n, {==}, {==}), N, eN, ok2, big2, hbx)
      %ec : {T.xunarchive(T.tarball(_)) == T.names(_) : List<&1, T.NMember>}
      E

# archive's statement
def ARC(ms: List<&1, T.Member>, +N: Nat, +eN: {1n+Lk.Bd(14n) == N : Nat}, +ok: {T.mmembers_okn(N, ms) == True{} : Bool}, +big: {BL.large(T.tarball(ms)) == True{} : Bool}) -> {T.xunarchive(T.tarball(ms)) == T.names(ms) : List<&1, T.NMember>}:
  ARC.c(ms, M1.MDUP(ms), N, eN, ok, big)
