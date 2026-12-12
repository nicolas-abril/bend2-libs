# The metadata members' archive, part 2 (proof/bm2): the pax-aware walk
# (T.xwalk_go) over T.tarball, as tar5's WALK over the old archive. The
# member reads are a hypothesis RDS (one per member: header_at_x reads the
# member's header at its offset, as read_head states; its head's length,
# a multiple of 4 and at least 512, gives the next offset), discharged
# where read_head and head_len are global lemmas. A directory (type flag
# '5') is skipped, as T.names skips it (STX).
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
import ../../byte-words/words.bend as Words

# the packed archive
def PA(+d: Nat, +xs: List<&2, U32>) -> Array<U32>:
  Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, [])))

# the head's bytes
def HB(+h: Hd.Mh, +data: List<&2, U32>) -> List<&2, U32>:
  BL.str_bytes(Hd.head(T.sized(h, data)))

# a pair as Data
def P2(A: Data, B: Data) -> Data:
  +Sigma<A, _ => B>

# what the walk needs of each member, at its offset off after pre in xs
# (PA(d, xs), the packed archive): its header read (e1), the offset past its head
# (e2), the head's length a multiple of 4 (e3) and 512 or more (e4)
def RDS(c: List<&2, M1.Mm>, +d: Nat, +xs: List<&2, U32>, +n: U32, +pre: List<&2, U32>, +off: U32) -> Data:
  match c:
    case Nil{}:
      Unit
    case Con{M1.Mm{+h, +data}, t}:
      +o = (off + Hd.head_len(T.sized(h, data)) - 512 : U32)
      +sz = U64.low(T.size_of(data))
      +HBl = Pk.lenn(HB(h, data))
      P2(P2({Ustar.header_at_x(PA(d, xs), off, n) == Ustar.Hdr{PA(d, xs), T.mh_path(h), T.size_of(data), T.mh_kind(h), o, False{}} : Ustar.Hdr}, P2({U32.to_nat((o + 512 : U32)) == Nat.add(Pk.lenn(pre), HBl) : Nat}, P2({Nat.double(Nat.double(Pk.q4(HBl))) == HBl : Nat}, {Nat.add(512n, Nat.sub(HBl, 512n)) == HBl : Nat}))), RDS(t, d, xs, n, BL.app(pre, T.mbytes(h, data)), (o + 512 + sz + Ustar.pad32(sz) : U32)))

# the step at a member: a directory is skipped, any other member is its
# path and data
def STX(b: Bool, +d: Nat, +xs: List<&2, U32>, +P: String, +o: U32, +sz: U32, +nx: U32, +n: U32, +p: Nat, +data: List<&2, U32>, -R: List<&1, T.NMember>,
    +er: {T.range(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), (o + 512 : U32), sz) == (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), data) : Array<U32> & List<&2, U32>},
    +ih: {T.xwalk_go(p, T.hdr_step(Ustar.header_at_x(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), nx, n)), n) == R : List<&1, T.NMember>})
    -> {T.xwalk_go(1n+p, T.step(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), P, o, sz, nx, b), n) == T.names_if(b, P, data, R) : List<&1, T.NMember>}:
  match b:
    case True{}:
      ih
    case False{}:
      %Equal.sym(Array<U32> & List<&2, U32>, T.range(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), (o + 512 : U32), sz), (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), data), er) : {T.xwalk_go(1n+p, T.step_put(_, P, nx), n) == T.names_if(False{}, P, data, R) : List<&1, T.NMember>}
      Equal.cong(List<&1, T.NMember>, List<&1, T.NMember>, l => Con{T.NMember{P, data}, l}, T.xwalk_go(p, T.hdr_step(Ustar.header_at_x(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), nx, n)), n), R, ih)

# The walk
# --------

def WALKX(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, c: List<&2, M1.Mm>, f: Nat, +pre: List<&2, U32>, +off: U32, +Q: Nat, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(xs) : Nat}, +hN: {Nat.is_lt(1n+Pk.lenn(xs), Lk.Bd(d)) == True{} : Bool}, +hx: {xs == BL.app(pre, T.tarball(M1.mup(c))) : List<&2, U32>}, +hoff: {U32.to_nat(off) == Pk.lenn(pre) : Nat}, +hQ: {Nat.double(Nat.double(Q)) == Pk.lenn(pre) : Nat}, +N: Nat, +ok: {T.mmembers_okn(N, M1.mup(c)) == True{} : Bool}, +rds: RDS(c, d, xs, n, pre, off), +hf: {Nat.is_lt(Pk.lenn(T.tarball(M1.mup(c))), Nat.mul(f, 512n)) == True{} : Bool}) -> {T.xwalk_go(f, T.hdr_step(Ustar.header_at_x(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n)), n) == T.names(M1.mup(c)) : List<&1, T.NMember>}:
  match c:
    case Nil{}:
      match f:
        case 0n:
          +E = Equal.cong(Ustar.Hdr, Ustar.Hdr, g => Ustar.hx_go(g, n), Ustar.header_at(PA(d, xs), off, n), Ustar.Hdr{PA(d, xs), SNil{}, U64.zero(), 0, off, True{}}, T5.HDR0(d, hd, h2, xs, hl, pre, hx, off, hoff, Q, hQ, n, hn, hN))
          %Equal.sym(Ustar.Hdr, Ustar.header_at_x(PA(d, xs), off, n), Ustar.Hdr{PA(d, xs), SNil{}, U64.zero(), 0, off, True{}}, E) : {T.xwalk_go(0n, T.hdr_step(_), n) == [] : List<&1, T.NMember>}
          {==}
        case 1n+(+p):
          +E = Equal.cong(Ustar.Hdr, Ustar.Hdr, g => Ustar.hx_go(g, n), Ustar.header_at(PA(d, xs), off, n), Ustar.Hdr{PA(d, xs), SNil{}, U64.zero(), 0, off, True{}}, T5.HDR0(d, hd, h2, xs, hl, pre, hx, off, hoff, Q, hQ, n, hn, hN))
          %Equal.sym(Ustar.Hdr, Ustar.header_at_x(PA(d, xs), off, n), Ustar.Hdr{PA(d, xs), SNil{}, U64.zero(), 0, off, True{}}, E) : {T.xwalk_go(1n+p, T.hdr_step(_), n) == [] : List<&1, T.NMember>}
          {==}
    case Con{M1.Mm{+h, +data}, +t}:
      match f:
        case 0n:
          +X = Pk.lenn(T.tarball(M1.mup(Con{M1.Mm{h, data}, t})))
          Arr.C1.Bool.clash.ft({T.xwalk_go(0n, T.hdr_step(Ustar.header_at_x(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), off, n)), n) == T.names(M1.mup(Con{M1.Mm{h, data}, t})) : List<&1, T.NMember>}, Equal.trans(Bool, False{}, Nat.is_lt(X, 0n), True{}, Equal.sym(Bool, Nat.is_lt(X, 0n), False{}, Arr.V.Lt.no0(X)), hf))
        case 1n+(+p):
          match rds:
            case (+r4, +rt):
              match r4:
                case (+e1, +r3):
                  match r3:
                    case (+e2, +r2):
                      match r2:
                        case (+e3, +e4):
                          +L = Pk.lenn(pre)
                          +B = Lk.Bd(d)
                          +Hb = HB(h, data)
                          +HBl = Pk.lenn(Hb)
                          +o = (off + Hd.head_len(T.sized(h, data)) - 512 : U32)
                          +sz = U64.low(T.size_of(data))
                          +PD = BL.zeros(U32.to_nat(Ustar.pad32(sz)))
                          +DP = BL.app(data, PD)
                          +MB = T.mbytes(h, data)
                          +Rt = T.tarball(M1.mup(t))
                          +R = Pk.lenn(Rt)
                          +ld = Pk.lenn(data)
                          +lp = Pk.lenn(PD)
                          +Y = Nat.add(ld, lp)
                          +Z5 = Nat.add(Y, R)
                          +okh = M1.MM.h(N, h, data, t, ok)
                          +okt = M1.MM.t(N, h, data, t, ok)
                          +hbd = M1.MH.b(N, h, data, okh)
                          +elp = Equal.sym(Nat, lp, U32.to_nat(Ustar.pad32(sz)), Lk.lenn.zeros(U32.to_nat(Ustar.pad32(sz))))
                          +eMB = Equal.trans(Nat, Pk.lenn(BL.app(Hb, DP)), Nat.add(HBl, Pk.lenn(DP)), Nat.add(HBl, Y), Lk.lenn.app(Hb, DP), Equal.cong(Nat, Nat, z => Nat.add(HBl, z), Pk.lenn(DP), Y, Lk.lenn.app(data, PD)))
                          +eM = Equal.trans(Nat, Pk.lenn(BL.app(MB, Rt)), Nat.add(Pk.lenn(MB), R), Nat.add(HBl, Z5), Lk.lenn.app(MB, Rt),
                            Equal.trans(Nat, Nat.add(Pk.lenn(MB), R), Nat.add(Nat.add(HBl, Y), R), Nat.add(HBl, Z5), Equal.cong(Nat, Nat, z => Nat.add(z, R), Pk.lenn(MB), Nat.add(HBl, Y), eMB), Arr.C4.Nat.add_assoc(HBl, Y, R)))
                          +pre1 = BL.app(pre, MB)
                          +hx1 = Equal.trans(List<&2, U32>, xs, BL.app(pre, BL.app(MB, Rt)), BL.app(pre1, Rt), hx, Equal.sym(List<&2, U32>, BL.app(pre1, Rt), BL.app(pre, BL.app(MB, Rt)), Lk.app.assoc(pre, MB, Rt)))
                          +lpre1 = Equal.trans(Nat, Pk.lenn(pre1), Nat.add(L, Pk.lenn(MB)), Nat.add(L, Nat.add(HBl, Y)), Lk.lenn.app(pre, MB), Equal.cong(Nat, Nat, z => Nat.add(L, z), Pk.lenn(MB), Nat.add(HBl, Y), eMB))
                          +hp1 = Nt.pref.lt(Pk.lenn(xs), Pk.lenn(pre1), R, B, Lk.lenx(xs, pre1, Rt, hx1), hN)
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
                          +pre2 = BL.app(pre, Hb)
                          +hx2 = Equal.trans(List<&2, U32>, xs, BL.app(pre, BL.app(BL.app(Hb, DP), Rt)), BL.app(pre2, BL.app(data, BL.app(PD, Rt))), hx,
                            Equal.trans(List<&2, U32>, BL.app(pre, BL.app(BL.app(Hb, DP), Rt)), BL.app(pre, BL.app(Hb, BL.app(data, BL.app(PD, Rt)))), BL.app(pre2, BL.app(data, BL.app(PD, Rt))),
                              Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(pre, l), BL.app(BL.app(Hb, DP), Rt), BL.app(Hb, BL.app(data, BL.app(PD, Rt))), Equal.trans(List<&2, U32>, BL.app(BL.app(Hb, DP), Rt), BL.app(Hb, BL.app(DP, Rt)), BL.app(Hb, BL.app(data, BL.app(PD, Rt))), Lk.app.assoc(Hb, DP, Rt), Equal.cong(List<&2, U32>, List<&2, U32>, l => BL.app(Hb, l), BL.app(DP, Rt), BL.app(data, BL.app(PD, Rt)), Lk.app.assoc(data, PD, Rt)))),
                              Equal.sym(List<&2, U32>, BL.app(pre2, BL.app(data, BL.app(PD, Rt))), BL.app(pre, BL.app(Hb, BL.app(data, BL.app(PD, Rt)))), Lk.app.assoc(pre, Hb, BL.app(data, BL.app(PD, Rt))))))
                          +lp2 = Lk.lenn.app(pre, Hb)
                          +hst = Equal.trans(Nat, U32.to_nat((o + 512 : U32)), S1, Pk.lenn(pre2), e2, Equal.sym(Nat, Pk.lenn(pre2), S1, lp2))
                          +hbr = Nt.lt.sub(Nat.add(Pk.lenn(pre2), ld), S2, B, Equal.cong(Nat, Nat, z => Nat.add(z, ld), Pk.lenn(pre2), S1, lp2), hS2)
                          +er = T5.RNG(d, hd, h2, xs, hl, pre2, data, BL.app(PD, Rt), hx2, (o + 512 : U32), hst, sz, hsz, hbd, hbr)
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
                          +Eh = Nat.sub(HBl, 512n)
                          +eM2 = Equal.trans(Nat, Pk.lenn(BL.app(MB, Rt)), Nat.add(HBl, Z5), Nat.add(512n, Nat.add(Eh, Z5)), eM,
                            Equal.trans(Nat, Nat.add(HBl, Z5), Nat.add(Nat.add(512n, Eh), Z5), Nat.add(512n, Nat.add(Eh, Z5)), Equal.cong(Nat, Nat, z => Nat.add(z, Z5), HBl, Nat.add(512n, Eh), Equal.sym(Nat, Nat.add(512n, Eh), HBl, e4)), Arr.C4.Nat.add_assoc(512n, Eh, Z5)))
                          +hf1a = Nt.lt.sub(Nat.add(512n, Nat.add(Eh, Z5)), Pk.lenn(BL.app(MB, Rt)), Nat.add(512n, Nat.mul(p, 512n)), Equal.sym(Nat, Pk.lenn(BL.app(MB, Rt)), Nat.add(512n, Nat.add(Eh, Z5)), eM2), hf)
                          +hf1b = Nt.lt.addl.inv(512n, Nat.add(Eh, Z5), Nat.mul(p, 512n), hf1a)
                          +W = Nat.add(Nat.add(Eh, Y), R)
                          +hf1c = Nt.lt.sub(W, Nat.add(Eh, Z5), Nat.mul(p, 512n), Arr.C4.Nat.add_assoc(Eh, Y, R), hf1b)
                          +hf1 = Nt.ltB(R, W, Nat.mul(p, 512n), Lk.le.addl(Nat.add(Eh, Y), R), hf1c)
                          +ih = WALKX(d, hd, h2, xs, hl, t, p, pre1, nx, Q1, n, hn, hN, hx1, hoff1, hQ1, N, okt, rt, hf1)
                          %Equal.sym(Ustar.Hdr, Ustar.header_at_x(PA(d, xs), off, n), Ustar.Hdr{PA(d, xs), T.mh_path(h), T.size_of(data), T.mh_kind(h), o, False{}}, e1) : {T.xwalk_go(1n+p, T.hdr_step(_), n) == T.names(M1.mup(Con{M1.Mm{h, data}, t})) : List<&1, T.NMember>}
                          STX(U32.is_eq(T.mh_kind(h), 53), d, xs, T.mh_path(h), o, sz, nx, n, p, data, T.names(M1.mup(t)), er, ih)

# The archive law, given the reads
# --------------------------------

# xunarchive(tarball(ms)) at the depth pack_sized picks (as tar5's TARd),
# for a K with 2^(1 + K) the large bound
def TARX.d(+c: List<&2, M1.Mm>, +K: Nat, +hK1: {Nat.is_lt(1n+K, 32n) == True{} : Bool}, +hq: {BL.pow2(30n) == BL.pow2(1n+K) : U32}, +hK2: {Nat.is_lt(2n+K, 32n) == True{} : Bool}, +h1023: {Nat.is_lt(1023n, Arr.AR.P2(1n+K)) == True{} : Bool}, +N: Nat, +ok: {T.mmembers_okn(N, M1.mup(c)) == True{} : Bool}, +big: {BL.large(T.tarball(M1.mup(c))) == True{} : Bool}, +rds: RDS(c, Lk.DZ(T.tarball(M1.mup(c))), T.tarball(M1.mup(c)), BL.len(T.tarball(M1.mup(c))), [], 0)) -> {T.xunarchive(T.tarball(M1.mup(c))) == T.names(M1.mup(c)) : List<&1, T.NMember>}:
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
  %Equal.sym(Words.Sink, BL.pack_sized(xs), Words.Sink{Arr.AR.toArr(Pk.packr(D, Lk.rev_onto(xs, []))), U32.shln(1, D), Lk.posn(xs, 0)}, Lk.PS.eq(xs, K, hK2, hB)) : {T.xwalk_of(_, BL.len(xs)) == T.names(M1.mup(c)) : List<&1, T.NMember>}
  WALKX(D, hd, h2, xs, hl, c, U32.to_nat((BL.len(xs) / 512 + 1 : U32)), [], 0, 0n, BL.len(xs), hn, hN, {==}, {==}, {==}, N, ok, rds, Lk.FUEL0(D, h2, BL.len(xs), Pk.lenn(xs), hn, hN))

def TARX(+c: List<&2, M1.Mm>, +N: Nat, +ok: {T.mmembers_okn(N, M1.mup(c)) == True{} : Bool}, +big: {BL.large(T.tarball(M1.mup(c))) == True{} : Bool}, +rds: RDS(c, Lk.DZ(T.tarball(M1.mup(c))), T.tarball(M1.mup(c)), BL.len(T.tarball(M1.mup(c))), [], 0)) -> {T.xunarchive(T.tarball(M1.mup(c))) == T.names(M1.mup(c)) : List<&1, T.NMember>}:
  TARX.d(c, 29n, {==}, {==}, {==}, Nt.H1023(13n, 29n, 10n, {==}, {==}), N, ok, big, rds)
