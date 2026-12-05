# tar cz's create loop, part 4: the loop on the machine. A batch with
# another after it runs its fill, its parts and the next batch's start
# (gzl3 BFr), whose window is the next history's (gzl2 st.win), so given the
# run from the next batch it writes the model's stream parts (GZS). From a
# batch's start, the run writes the trailer after the stream parts of the
# batches from there (GZL).
import Base
import ../../deflate/proof/array.bend as Arr
import ../../deflate/proof/packed.bend as Pk
import ../../deflate/proof/link.bend as Lk
import ../../deflate/proof/concat.bend as Cn
import ../../deflate/proof/stl1.bend as F
import ../../deflate/tar.bend as T
import ../../deflate/roundtrip.bend as R
import ../../deflate/deflate.bend as D
import ../../gzip-frame/gzip.bend as Gz
import ../../byte-words/words.bend as Words
import ../core.bend as Tar
import ./cm.bend as CM
import ./fm.bend as M
import ./fs2.bend as F2
import ./em.bend as EM
import ./gzb.bend as GB
import ./cc2.bend as CC2
import ./gzl1.bend as G1
import ./gzl2.bend as G2
import ./gzl3.bend as G3

# a batch with another after it, given the run from the next
def GZS(+vb: Bool, +ot: String, +hot: {String.eq(ot, "/dev/stdout") == False{} : Bool}, +m: Nat, +g: M.GsD, +H: List<&2, U32>, +dc: U32, +crc: U32, +total: U32, +k: U32, +level: U32, +dep: U32, +pay: U32, +out: List<&2, U32>, +W: List<&2, Tar.Wf>, +th: U32, +q: Nat,+B23: Nat, +P24: Nat, +B29: Nat, 
    +eb: {M.pf.done(G1.fr(g, H, dc, pay, W)) == False{} : Bool},
    +hd: {Nat.is_lt(U32.to_nat(dep), 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+U32.to_nat(dep), 32n) == True{} : Bool}, +h31: {Nat.is_lt(2n+U32.to_nat(dep), 31n) == True{} : Bool},
    +hD: {Nat.is_lt(12n, U32.to_nat(dep)) == True{} : Bool}, +hd30: {Nat.is_lt(U32.to_nat(dep), 30n) == True{} : Bool},
    +hk: {G2.gzok(2n+m, g, H, dc, k, dep, pay, W, B23, P24, B29) == True{} : Bool},
    +ih: {G3.ms(vb, ot, hot, M.pf.g(G1.fr(g, H, dc, pay, W)), R.push_bytes(G1.pb(g, dc, pay, W), H), 32768, GB.bcv(dep, M.pf.acc(G1.fr(g, H, dc, pay, W)), dc, M.pf.pos(G1.fr(g, H, dc, pay, W)), crc), (total + (M.pf.pos(G1.fr(g, H, dc, pay, W)) - dc : U32) : U32), level, dep, pay, EM.pso(GB.bps(dep, M.pf.acc(G1.fr(g, H, dc, pay, W)), dc, M.pf.pos(G1.fr(g, H, dc, pay, W)), level, False{}), out), W, th, Nat.add(G2.gzt(1n+m, M.pf.g(G1.fr(g, H, dc, pay, W)), R.push_bytes(G1.pb(g, dc, pay, W), H), 32768, level, dep, pay, W), q))
      == G3.mr(1n+m, M.pf.g(G1.fr(g, H, dc, pay, W)), R.push_bytes(G1.pb(g, dc, pay, W), H), 32768, GB.bcv(dep, M.pf.acc(G1.fr(g, H, dc, pay, W)), dc, M.pf.pos(G1.fr(g, H, dc, pay, W)), crc), (total + (M.pf.pos(G1.fr(g, H, dc, pay, W)) - dc : U32) : U32), level, dep, pay, EM.pso(GB.bps(dep, M.pf.acc(G1.fr(g, H, dc, pay, W)), dc, M.pf.pos(G1.fr(g, H, dc, pay, W)), level, False{}), out), W) : List<&2, U32>}, +e23: {Lk.Bd(23n) == B23 : Nat}, +e24: {1n+Arr.AR.P2(24n) == P24 : Nat})
    -> {G3.ms(vb, ot, hot, g, H, dc, crc, total, level, dep, pay, out, W, th, Nat.add(G2.gzt(2n+m, g, H, dc, level, dep, pay, W), q)) == G3.mr(2n+m, g, H, dc, crc, total, level, dep, pay, out, W) : List<&2, U32>}:
  -L = List<&2, U32>
  -S = List<&1, Words.Sink>
  +D = U32.to_nat(dep)
  +r = G1.fr(g, H, dc, pay, W)
  +b = G1.pb(g, dc, pay, W)
  +a = M.pf.acc(r)
  +p = M.pf.pos(r)
  +K = M.pf.k(r)
  +d = M.pf.done(r)
  +g1 = M.pf.g(r)
  +H1 = R.push_bytes(b, H)
  +Gn = G2.gzt(1n+m, g1, H1, 32768, level, dep, pay, W)
  +BC = GB.bcv(dep, a, dc, p, crc)
  +TT = (total + (p - dc : U32) : U32)
  +CN = G2.crcF(1n+m, g1, H1, 32768, BC, dep, pay, W)
  +TN = G2.totF(1n+m, g1, H1, 32768, TT, pay, W)
  +PN = EM.pn(GB.bps(dep, a, dc, p, level, False{}))
  +Pb = Cn.catb(GB.bps(dep, a, dc, p, level, False{}), [])
  +O1 = EM.pso(GB.bps(dep, a, dc, p, level, False{}), out)
  +Y1 = Cn.catb(R.stream_parts(level, G2.bsF(1n+m, g1, H1, 32768, pay, W), H1, []), [])
  +TR = R.sink_onto(Gz.trailer(Words.sink_new(), CN, TN), [])
  +hb = G2.ok.bf(1n+m, g, H, dc, k, dep, pay, W, B23, P24, B29, hk)
  +c = G1.pb(g1, 32768, pay, W)
  -u = G2.pick_bs(M.pf.done(G1.fr(g1, H1, 32768, pay, W)), G2.bsF(m, M.pf.g(G1.fr(g1, H1, 32768, pay, W)), R.push_bytes(c, H1), 32768, pay, W))
  +X0 = G3.ms(vb, ot, hot, g, H, dc, crc, total, level, dep, pay, out, W, th, Nat.add(Nat.add(K, Nat.add(EM.pn(GB.bps(dep, a, dc, p, level, d)), G2.pick_n(d, Gn))), q))
  +X1 = G3.ms(vb, ot, hot, g, H, dc, crc, total, level, dep, pay, out, W, th, Nat.add(Nat.add(K, Nat.add(PN, Gn)), q))
  +X2 = G3.ms(vb, ot, hot, g, H, dc, crc, total, level, dep, pay, out, W, th, Nat.add(K, Nat.add(Nat.add(PN, Gn), q)))
  +X3 = G3.ms(vb, ot, hot, g, H, dc, crc, total, level, dep, pay, out, W, th, Nat.add(K, Nat.add(PN, Nat.add(Gn, q))))
  +X4 = F2.FR(vb, ot, hot, r, True{}, level, dep, pay, dc, crc, total, out, W, th, Nat.add(PN, Nat.add(Gn, q)))
  +X5 = Tar.wc_go(Nat.add(Gn, q), Tar.wc_turn(Tar.fill_start(M.gup(g1), Words.Sink{Arr.AR.toArr(Pk.packr(D, Lk.rev_onto(R.carry(a), []))), Tar.batch_cap(dep), 32768}, 32768, BC, TT, CM.cfg(vb, ot, True{}, level, dep, pay)), O1, W, th), W, th)
  +X6 = G3.ms(vb, ot, hot, g1, H1, 32768, BC, TT, level, dep, pay, O1, W, th, Nat.add(Gn, q))
  +X7 = G3.mr(1n+m, g1, H1, 32768, BC, TT, level, dep, pay, O1, W)
  +X8 = List.reverse(&2, U32, Lk.rev_onto(TR, Lk.rev_onto(Y1, Lk.rev_onto(Pb, out))))
  +X9 = List.reverse(&2, U32, Lk.rev_onto(TR, Lk.rev_onto(Cn.lapp(Pb, Y1), out)))
  +X10 = List.reverse(&2, U32, Lk.rev_onto(TR, Lk.rev_onto(Cn.lapp(F.PC(R.batch_parts(level, R.carry(H), b, False{}), []), Y1), out)))
  +X11 = List.reverse(&2, U32, Lk.rev_onto(TR, Lk.rev_onto(Cn.catb(R.stream_parts(level, Con{b, G2.bsF(1n+m, g1, H1, 32768, pay, W)}, H, []), []), out)))
  +X12 = G3.mr(2n+m, g, H, dc, crc, total, level, dep, pay, out, W)
  +e1 = Equal.cong(Bool, L, z => G3.ms(vb, ot, hot, g, H, dc, crc, total, level, dep, pay, out, W, th, Nat.add(Nat.add(K, Nat.add(EM.pn(GB.bps(dep, a, dc, p, level, z)), G2.pick_n(z, Gn))), q)), d, False{}, eb)
  +e2 = Equal.cong(Nat, L, z => G3.ms(vb, ot, hot, g, H, dc, crc, total, level, dep, pay, out, W, th, z), Nat.add(Nat.add(K, Nat.add(PN, Gn)), q), Nat.add(K, Nat.add(Nat.add(PN, Gn), q)), Arr.C4.Nat.add_assoc(K, Nat.add(PN, Gn), q))
  +e3 = Equal.cong(Nat, L, z => G3.ms(vb, ot, hot, g, H, dc, crc, total, level, dep, pay, out, W, th, Nat.add(K, z)), Nat.add(Nat.add(PN, Gn), q), Nat.add(PN, Nat.add(Gn, q)), Arr.C4.Nat.add_assoc(PN, Gn, q))
  +e4 = F2.FS(vb, ot, hot, 16384n, True{}, g, Lk.rev_onto(R.carry(H), []), dc, True{}, level, dep, pay, dc, crc, total, out, W, th, Nat.add(PN, Nat.add(Gn, q)), hd, h2, G2.ok.pk(1n+m, g, H, dc, k, dep, pay, W, B23, P24, B29, hk))
  +e5 = G3.BFr(vb, ot, hot, r, level, dep, pay, dc, crc, total, out, W, th, Nat.add(Gn, q), hD, hd30,
    Pk.eq.true(U32.to_nat(p), Pk.lenn(a), G2.bf.c1(r, b, H, dc, k, D, B23, P24, B29, hb)), G2.st.h32(g, H, dc, k, pay, W, D, B23, P24, B29, hb, eb), G2.bf.c2(r, b, H, dc, k, D, B23, P24, B29, hb), G2.bf.c4(r, b, H, dc, k, D, B23, P24, B29, hb), eb)
  +e6 = Equal.cong(L, L, z => Tar.wc_go(Nat.add(Gn, q), Tar.wc_turn(Tar.fill_start(M.gup(g1), Words.Sink{Arr.AR.toArr(Pk.packr(D, z)), Tar.batch_cap(dep), 32768}, 32768, BC, TT, CM.cfg(vb, ot, True{}, level, dep, pay)), O1, W, th), W, th), Lk.rev_onto(R.carry(a), []), Lk.rev_onto(R.carry(H1), []), G2.st.win(g, H, dc, pay, W))
  +e8 = Equal.cong(L, L, z => List.reverse(&2, U32, Lk.rev_onto(TR, Lk.rev_onto(Y1, z))), O1, Lk.rev_onto(Pb, out), EM.BR(GB.bps(dep, a, dc, p, level, False{}), out))
  +e9 = Equal.cong(L, L, z => List.reverse(&2, U32, Lk.rev_onto(TR, z)), Lk.rev_onto(Y1, Lk.rev_onto(Pb, out)), Lk.rev_onto(Cn.lapp(Pb, Y1), out), Equal.sym(L, Lk.rev_onto(Cn.lapp(Pb, Y1), out), Lk.rev_onto(Y1, Lk.rev_onto(Pb, out)), EM.ro.app(Pb, Y1, out)))
  +ePb = Equal.trans(L, Pb, Cn.catb(D.parts_list(R.batch_parts(level, R.carry(H), b, False{}), []), []), F.PC(R.batch_parts(level, R.carry(H), b, False{}), []),
    Equal.cong(S, L, z => Cn.catb(z, []), GB.bps(dep, a, dc, p, level, False{}), D.parts_list(R.batch_parts(level, R.carry(H), b, False{}), []), Equal.sym(S, D.parts_list(R.batch_parts(level, R.carry(H), b, False{}), []), GB.bps(dep, a, dc, p, level, False{}), G2.st.mb(False{}, g, H, dc, k, level, dep, pay, W, B23, P24, B29, h31, hb, e23, e24))),
    F.PA(R.batch_parts(level, R.carry(H), b, False{}), [], []))
  +e10 = Equal.cong(L, L, z => List.reverse(&2, U32, Lk.rev_onto(TR, Lk.rev_onto(Cn.lapp(z, Y1), out))), Pb, F.PC(R.batch_parts(level, R.carry(H), b, False{}), []), ePb)
  +e11 = Equal.cong(L, L, z => List.reverse(&2, U32, Lk.rev_onto(TR, Lk.rev_onto(z, out))), Cn.lapp(F.PC(R.batch_parts(level, R.carry(H), b, False{}), []), Y1), Cn.catb(R.stream_parts(level, Con{b, G2.bsF(1n+m, g1, H1, 32768, pay, W)}, H, []), []),
    Equal.sym(L, Cn.catb(R.stream_parts(level, Con{b, G2.bsF(1n+m, g1, H1, 32768, pay, W)}, H, []), []), Cn.lapp(F.PC(R.batch_parts(level, R.carry(H), b, False{}), []), Y1), F.EZ(level, b, c, u, H)))
  +e12 = Equal.cong(Bool, L, z => List.reverse(&2, U32, Lk.rev_onto(R.sink_onto(Gz.trailer(Words.sink_new(), G2.pick_u(z, BC, CN), G2.pick_u(z, TT, TN)), []), Lk.rev_onto(Cn.catb(R.stream_parts(level, Con{b, G2.pick_bs(z, G2.bsF(1n+m, g1, H1, 32768, pay, W))}, H, []), []), out))), False{}, d, Equal.sym(Bool, d, False{}, eb))
  Equal.trans(L, X0, X1, X12, e1, Equal.trans(L, X1, X2, X12, e2, Equal.trans(L, X2, X3, X12, e3, Equal.trans(L, X3, X4, X12, e4,
    Equal.trans(L, X4, X5, X12, e5, Equal.trans(L, X5, X6, X12, e6, Equal.trans(L, X6, X7, X12, ih, Equal.trans(L, X7, X8, X12, e8,
      Equal.trans(L, X8, X9, X12, e9, Equal.trans(L, X9, X10, X12, e10, Equal.trans(L, X10, X11, X12, e11, e12)))))))))))

# from a batch's start, nb batches to the last
def GZL(+vb: Bool, +ot: String, +hot: {String.eq(ot, "/dev/stdout") == False{} : Bool}, nb: Nat, B: Bool, +g: M.GsD, +H: List<&2, U32>, +dc: U32, +crc: U32, +total: U32, +k: U32, +level: U32, +dep: U32, +pay: U32, +out: List<&2, U32>, +W: List<&2, Tar.Wf>, +th: U32, +q: Nat,+B23: Nat, +P24: Nat, +B29: Nat, 
    +eb: {M.pf.done(G1.fr(g, H, dc, pay, W)) == B : Bool},
    +hd: {Nat.is_lt(U32.to_nat(dep), 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+U32.to_nat(dep), 32n) == True{} : Bool}, +h31: {Nat.is_lt(2n+U32.to_nat(dep), 31n) == True{} : Bool},
    +hD: {Nat.is_lt(12n, U32.to_nat(dep)) == True{} : Bool}, +hd30: {Nat.is_lt(U32.to_nat(dep), 30n) == True{} : Bool},
    +hk: {G2.gzok(nb, g, H, dc, k, dep, pay, W, B23, P24, B29) == True{} : Bool}, +e23: {Lk.Bd(23n) == B23 : Nat}, +e24: {1n+Arr.AR.P2(24n) == P24 : Nat})
    -> {G3.ms(vb, ot, hot, g, H, dc, crc, total, level, dep, pay, out, W, th, Nat.add(G2.gzt(nb, g, H, dc, level, dep, pay, W), q)) == G3.mr(nb, g, H, dc, crc, total, level, dep, pay, out, W) : List<&2, U32>}:
  match nb, B:
    case 0n, b:
      Arr.C1.Bool.clash.ft({G3.ms(vb, ot, hot, g, H, dc, crc, total, level, dep, pay, out, W, th, Nat.add(G2.gzt(0n, g, H, dc, level, dep, pay, W), q)) == G3.mr(0n, g, H, dc, crc, total, level, dep, pay, out, W) : List<&2, U32>}, hk)
    case 1n, True{}:
      G3.GZT(vb, ot, hot, 0n, g, H, dc, crc, total, k, level, dep, pay, out, W, th, q, B23, P24, B29, eb, hd, h2, h31, hk, e23, e24)
    case 1n, False{}:
      Arr.C1.Bool.clash.ft({G3.ms(vb, ot, hot, g, H, dc, crc, total, level, dep, pay, out, W, th, Nat.add(G2.gzt(1n, g, H, dc, level, dep, pay, W), q)) == G3.mr(1n, g, H, dc, crc, total, level, dep, pay, out, W) : List<&2, U32>}, G2.ok.next(0n, g, H, dc, k, dep, pay, W, B23, P24, B29, eb, hk))
    case 2n+(+m), True{}:
      G3.GZT(vb, ot, hot, 1n+m, g, H, dc, crc, total, k, level, dep, pay, out, W, th, q, B23, P24, B29, eb, hd, h2, h31, hk, e23, e24)
    case 2n+(+m), False{}:
      +r = G1.fr(g, H, dc, pay, W)
      +g1 = M.pf.g(r)
      +H1 = R.push_bytes(G1.pb(g, dc, pay, W), H)
      +O1 = EM.pso(GB.bps(dep, M.pf.acc(r), dc, M.pf.pos(r), level, False{}), out)
      +BC = GB.bcv(dep, M.pf.acc(r), dc, M.pf.pos(r), crc)
      +TT = (total + (M.pf.pos(r) - dc : U32) : U32)
      +ih = GZL(vb, ot, hot, 1n+m, M.pf.done(G1.fr(g1, H1, 32768, pay, W)), g1, H1, 32768, BC, TT, (k + 1 : U32), level, dep, pay, O1, W, th, q, B23, P24, B29, {==}, hd, h2, h31, hD, hd30, G2.ok.next(1n+m, g, H, dc, k, dep, pay, W, B23, P24, B29, eb, hk), e23, e24)
      GZS(vb, ot, hot, m, g, H, dc, crc, total, k, level, dep, pay, out, W, th, q, B23, P24, B29, eb, hd, h2, h31, hD, hd30, hk, ih, e23, e24)
