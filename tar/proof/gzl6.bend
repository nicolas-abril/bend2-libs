# tar cz: with fuel for the manifest and the batches, and the batches'
# facts (gzl2's gzok from the first batch, its bounds the constants
# Bd(23), P2(24)+1, Bd(29)), the run writes the model's
# gzip stream of its batches (GZC): the manifest (cm), the gzip header
# (em HEAD), the batches (gzl4 GZL), then the trailer, whose size is the
# archive's (TOTEQ). The batches put together are the world's archive
# (GZA), and the gzip law covers them (GZB).
import Base
import ../../deflate/proof/array.bend as Arr
import ../../deflate/proof/packed.bend as Pk
import ../../deflate/proof/link.bend as Lk
import ../../deflate/proof/hft.bend as Hf
import ../../deflate/proof/concat.bend as Cn
import ../../deflate/proof/tar2.bend as T2
import ../../deflate/proof/gzl.bend as GZ
import ../../deflate/tar.bend as T
import ../../deflate/roundtrip.bend as R
import ../../gzip-frame/gzip.bend as Gz
import ../../ustar/ustar.bend as Ustar
import ../../byte-words/words.bend as Words
import ../core.bend as Tar
import ../world.bend as Wo
import ./cm.bend as CM
import ./fm.bend as M
import ./gl.bend as GL
import ./pc.bend as PC
import ./cf.bend as CF
import ./em.bend as EM
import ./gzl1.bend as G1
import ./gzl2.bend as G2
import ./gzl3.bend as G3
import ./gzl4.bend as G3L
import ./gzl5.bend as G4

# The run's batches
# -----------------

def bsT(+nb: Nat, +W: List<&2, Tar.Wf>, +th: U32) -> List<&1, List<&2, U32>>:
  G2.bsF(nb, PC.g0(W), [], 0, PC.pay(th), W)

def crcT(+nb: Nat, +W: List<&2, Tar.Wf>, +th: U32) -> U32:
  G2.crcF(nb, PC.g0(W), [], 0, 0, PC.dep(th), PC.pay(th), W)

def totT(+nb: Nat, +W: List<&2, Tar.Wf>, +th: U32) -> U32:
  G2.totF(nb, PC.g0(W), [], 0, 0, PC.pay(th), W)

def gztT(+nb: Nat, +W: List<&2, Tar.Wf>, +th: U32, +level: U32) -> Nat:
  G2.gzt(nb, PC.g0(W), [], 0, level, PC.dep(th), PC.pay(th), W)


# the first batch's done
def d0(+W: List<&2, Tar.Wf>, +th: U32) -> Bool:
  M.pf.done(G1.fr(PC.g0(W), [], 0, PC.pay(th), W))

# The batches in the model
# ------------------------

def GZA(+W: List<&2, Tar.Wf>, +th: U32, +nb: Nat, +hk: {G2.gzok(nb, PC.g0(W), [], 0, 0, PC.dep(th), PC.pay(th), W, Lk.Bd(23n), 1n+Arr.AR.P2(24n), Lk.Bd(29n)) == True{} : Bool}, +hW: {Wo.distinct(W) == True{} : Bool})
    -> {R.all_bytes(bsT(nb, W, th)) == T.xarchive(Wo.members(W)) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, R.all_bytes(bsT(nb, W, th)), M.gs(W, PC.g0(W)), T.xarchive(Wo.members(W)),
    G4.ALLB(nb, d0(W, th), PC.g0(W), [], 0, 0, PC.dep(th), PC.pay(th), W, Lk.Bd(23n), 1n+Arr.AR.P2(24n), Lk.Bd(29n), {==}, hk), GL.GL(W, hW))

def GZB(+W: List<&2, Tar.Wf>, +th: U32, +nb: Nat, +hk: {G2.gzok(nb, PC.g0(W), [], 0, 0, PC.dep(th), PC.pay(th), W, Lk.Bd(23n), 1n+Arr.AR.P2(24n), Lk.Bd(29n)) == True{} : Bool}) -> {R.batches_ok(bsT(nb, W, th)) == True{} : Bool}:
  G4.BOK(nb, d0(W, th), PC.g0(W), [], 0, 0, PC.dep(th), PC.pay(th), W, Lk.Bd(23n), 1n+Arr.AR.P2(24n), Lk.Bd(29n), {==}, hk)

# the bound from no history, at any bound B
def tb0(+A: List<&2, U32>, +B: Nat, +h: {Nat.is_lt(Nat.add(Pk.lenn([]), Pk.lenn(A)), B) == True{} : Bool}) -> {Nat.is_lt(Pk.lenn(A), B) == True{} : Bool}:
  h

# the trailer's size is the archive's
def TOTEQ(+W: List<&2, Tar.Wf>, +th: U32, +nb: Nat, +hk: {G2.gzok(nb, PC.g0(W), [], 0, 0, PC.dep(th), PC.pay(th), W, Lk.Bd(23n), 1n+Arr.AR.P2(24n), Lk.Bd(29n)) == True{} : Bool}, +hW: {Wo.distinct(W) == True{} : Bool})
    -> {totT(nb, W, th) == R.len(T.xarchive(Wo.members(W))) : U32}:
  -L = List<&2, U32>
  +A = R.all_bytes(bsT(nb, W, th))
  +X = T.xarchive(Wo.members(W))
  +ea = GZA(W, th, nb, hk, hW)
  +el = Equal.cong(L, Nat, z => Pk.lenn(z), A, X, ea)
  +e1 = G4.TOT(nb, d0(W, th), PC.g0(W), [], 0, 0, 0, PC.dep(th), PC.pay(th), W, Lk.Bd(23n), 1n+Arr.AR.P2(24n), Lk.Bd(29n), {==}, Arr.BP.U.zero(), hk, {==})
  +AF = R.all_bytes(G2.bsF(nb, PC.g0(W), [], 0, PC.pay(th), W))
  +hb = T2.lt.sub(Pk.lenn(X), Pk.lenn(AF), Lk.Bd(29n), Equal.sym(Nat, Pk.lenn(AF), Pk.lenn(X), el), tb0(AF, Lk.Bd(29n), G4.TB(nb, d0(W, th), PC.g0(W), [], 0, 0, PC.dep(th), PC.pay(th), W, Lk.Bd(23n), 1n+Arr.AR.P2(24n), Lk.Bd(29n), {==}, hk)))
  +e2 = T2.len.v(X, 29n, {==}, hb)
  Hf.uinj(totT(nb, W, th), R.len(X), Equal.trans(Nat, U32.to_nat(totT(nb, W, th)), Pk.lenn(A), U32.to_nat(R.len(X)), e1,
    Equal.trans(Nat, Pk.lenn(A), Pk.lenn(X), U32.to_nat(R.len(X)), el, Equal.sym(Nat, U32.to_nat(R.len(X)), Pk.lenn(X), e2))))

# The output
# ----------

# the header, the stream's bytes Y and the trailer, given the Sinks S2
# after the header read as Y then the trailer's bytes
def FIN(+level: U32, +crc: U32, +n: U32, +Y: List<&2, U32>, S2: List<&1, Words.Sink>,
    +hs: {Cn.catb(S2, []) == Cn.lapp(Y, R.sink_onto(Gz.trailer(Words.sink_new(), crc, n), [])) : List<&2, U32>})
    -> {List.reverse(&2, U32, Lk.rev_onto(R.sink_onto(Gz.trailer(Words.sink_new(), crc, n), []), Lk.rev_onto(Y, Lk.rev_onto(R.sink_onto(Gz.header(Words.sink_new(), level), []), [])))) == R.sinks_bytes(Con{Gz.header(Words.sink_new(), level), S2}) : List<&2, U32>}:
  -L = List<&2, U32>
  +Hb = R.sink_onto(Gz.header(Words.sink_new(), level), [])
  +Tb = R.sink_onto(Gz.trailer(Words.sink_new(), crc, n), [])
  +X0 = List.reverse(&2, U32, Lk.rev_onto(Tb, Lk.rev_onto(Y, Lk.rev_onto(Hb, []))))
  +X1 = List.reverse(&2, U32, Lk.rev_onto(Cn.lapp(Y, Tb), Lk.rev_onto(Hb, [])))
  +X2 = List.reverse(&2, U32, Lk.rev_onto(Cn.lapp(Hb, Cn.lapp(Y, Tb)), []))
  +X3 = Cn.lapp(Hb, Cn.lapp(Y, Tb))
  +X4 = R.sink_onto(Gz.header(Words.sink_new(), level), Cn.lapp(Y, Tb))
  -X5 = R.sink_onto(Gz.header(Words.sink_new(), level), Cn.catb(S2, []))
  -X6 = R.sinks_bytes(Con{Gz.header(Words.sink_new(), level), S2})
  +e1 = Equal.cong(L, L, z => List.reverse(&2, U32, z), Lk.rev_onto(Tb, Lk.rev_onto(Y, Lk.rev_onto(Hb, []))), Lk.rev_onto(Cn.lapp(Y, Tb), Lk.rev_onto(Hb, [])), Equal.sym(L, Lk.rev_onto(Cn.lapp(Y, Tb), Lk.rev_onto(Hb, [])), Lk.rev_onto(Tb, Lk.rev_onto(Y, Lk.rev_onto(Hb, []))), EM.ro.app(Y, Tb, Lk.rev_onto(Hb, []))))
  +e2 = Equal.cong(L, L, z => List.reverse(&2, U32, z), Lk.rev_onto(Cn.lapp(Y, Tb), Lk.rev_onto(Hb, [])), Lk.rev_onto(Cn.lapp(Hb, Cn.lapp(Y, Tb)), []), Equal.sym(L, Lk.rev_onto(Cn.lapp(Hb, Cn.lapp(Y, Tb)), []), Lk.rev_onto(Cn.lapp(Y, Tb), Lk.rev_onto(Hb, [])), EM.ro.app(Hb, Cn.lapp(Y, Tb), [])))
  +e3 = EM.rv(Cn.lapp(Hb, Cn.lapp(Y, Tb)), [])
  +e4 = Equal.sym(L, X4, X3, Cn.so.split2(Gz.header(Words.sink_new(), level), [], Cn.lapp(Y, Tb)))
  +e5 = Equal.cong(L, L, z => R.sink_onto(Gz.header(Words.sink_new(), level), z), Cn.lapp(Y, Tb), Cn.catb(S2, []), Equal.sym(L, Cn.catb(S2, []), Cn.lapp(Y, Tb), hs))
  +e6 = Equal.sym(L, X6, X5, Cn.sb.cat(Con{Gz.header(Words.sink_new(), level), S2}))
  Equal.trans(L, X0, X1, X6, e1, Equal.trans(L, X1, X2, X6, e2, Equal.trans(L, X2, X3, X6, e3, Equal.trans(L, X3, X4, X6, e4, Equal.trans(L, X4, X5, X6, e5, e6)))))

def FINN(nb: Nat, +W: List<&2, Tar.Wf>, +th: U32, +level: U32, +n: U32, +hk: {G2.gzok(nb, PC.g0(W), [], 0, 0, PC.dep(th), PC.pay(th), W, Lk.Bd(23n), 1n+Arr.AR.P2(24n), Lk.Bd(29n)) == True{} : Bool})
    -> {List.reverse(&2, U32, Lk.rev_onto(R.sink_onto(Gz.trailer(Words.sink_new(), crcT(nb, W, th), n), []), Lk.rev_onto(Cn.catb(R.stream_parts(level, bsT(nb, W, th), [], []), []), Lk.rev_onto(R.sink_onto(Gz.header(Words.sink_new(), level), []), [])))) == R.gz_stream(level, crcT(nb, W, th), bsT(nb, W, th), n) : List<&2, U32>}:
  match nb:
    case 0n:
      Arr.C1.Bool.clash.ft({List.reverse(&2, U32, Lk.rev_onto(R.sink_onto(Gz.trailer(Words.sink_new(), crcT(0n, W, th), n), []), Lk.rev_onto(Cn.catb(R.stream_parts(level, bsT(0n, W, th), [], []), []), Lk.rev_onto(R.sink_onto(Gz.header(Words.sink_new(), level), []), [])))) == R.gz_stream(level, crcT(0n, W, th), bsT(0n, W, th), n) : List<&2, U32>}, hk)
    case 1n+(+k):
      +g = PC.g0(W)
      +P = PC.pay(th)
      +C = crcT(1n+k, W, th)
      +b = G1.pb(g, 0, P, W)
      FIN(level, C, n, Cn.catb(R.stream_parts(level, bsT(1n+k, W, th), [], []), []), R.stream_parts(level, bsT(1n+k, W, th), [], [Gz.trailer(Words.sink_new(), C, n)]),
        GZ.SPR(G2.pick_bs(M.pf.done(G1.fr(g, [], 0, P, W)), G2.bsF(k, M.pf.g(G1.fr(g, [], 0, P, W)), R.push_bytes(b, []), 32768, P, W)), b, level, [], [Gz.trailer(Words.sink_new(), C, n)], []))

# The run
# -------

def GZC(+vb: Bool, +ot: String, +hot: {String.eq(ot, "/dev/stdout") == False{} : Bool}, +W: List<&2, Tar.Wf>, +level: U32, +th: U32, +nb: Nat, +F: Nat,
    +hk: {G2.gzok(nb, PC.g0(W), [], 0, 0, PC.dep(th), PC.pay(th), W, Lk.Bd(23n), 1n+Arr.AR.P2(24n), Lk.Bd(29n)) == True{} : Bool}, +hW: {Wo.distinct(W) == True{} : Bool},
    +hf: {CM.allf(W, Wo.names(W)) == True{} : Bool}, +hok: {CM.ckok(CM.mrev(W, Wo.names(W), []), [], [], 0, True{}) == True{} : Bool}, +hs: {GL.small(W, Wo.names(W)) == True{} : Bool},
    +hF: {Nat.is_lt(1n+Nat.add(CM.nlv(vb, Wo.names(W)), 2n+gztT(nb, W, th, level)), F) == True{} : Bool})
    -> {Tar.wc_go(F, Tar.wc_turn(Tar.create_start(Wo.names(W), True{}, vb, ot, level), [], W, th), W, th) == R.gz_stream(level, crcT(nb, W, th), bsT(nb, W, th), R.len(T.xarchive(Wo.members(W)))) : List<&2, U32>}:
  -L = List<&2, U32>
  +ns = Wo.names(W)
  +D = PC.dep(th)
  +P = PC.pay(th)
  +c = CM.cfg(vb, ot, True{}, level, D, P)
  +g = PC.g0(W)
  +NL = CM.nlv(vb, ns)
  +TG = gztT(nb, W, th, level)
  +Q = Nat.sub(F, 2n+Nat.add(NL, 2n+TG))
  +A = CM.mrev(W, ns, [])
  +O0 = Lk.rev_onto(R.sink_onto(Gz.header(Words.sink_new(), level), []), [])
  +CR = crcT(nb, W, th)
  +LA = R.len(T.xarchive(Wo.members(W)))
  +ef = PC.FU(1n+Nat.add(NL, 2n+TG), F, hF)
  +er = Arr.C4.Nat.add_assoc(NL, 2n+TG, 1n+Q)
  +E1 = Nat.add(1n+Nat.add(NL, 2n+TG), 1n+Q)
  +e0 = Equal.cong(Nat, L, z => Tar.wc_go(z, Tar.wc_turn(Tar.create_start(ns, True{}, vb, ot, level), [], W, th), W, th), F, (1n+Nat.add(NL, 2n+Nat.add(TG, 1n+Q))), Equal.trans(Nat, F, E1, (1n+Nat.add(NL, 2n+Nat.add(TG, 1n+Q))), ef, Equal.cong(Nat, Nat, z => 1n+z, Nat.add(Nat.add(NL, 2n+TG), 1n+Q), Nat.add(NL, 2n+Nat.add(TG, 1n+Q)), er)))
  +e1 = CM.S0(vb, ot, hot, ns, True{}, level, W, th, Nat.add(NL, 2n+Nat.add(TG, 1n+Q)))
  +e2 = CM.MAN(vb, ot, hot, ns, [], True{}, level, D, P, [], W, th, 2n+Nat.add(TG, 1n+Q), hf)
  +e3 = CM.END(vb, ot, hot, A, True{}, level, D, P, [], W, th, 1n+Nat.add(TG, 1n+Q), hok)
  +e4 = EM.HEAD(vb, ot, hot, M.tup(List.reverse(&2, M.TmD, A)), level, D, P, [], W, th, Nat.add(TG, 1n+Q))
  +em = Equal.cong(List<&2, M.TmD>, List<&1, Ustar.Tm>, z => M.tup(z), List.reverse(&2, M.TmD, A), GL.tms(W, ns), Equal.trans(List<&2, M.TmD>, List.reverse(&2, M.TmD, A), GL.tmsL(W, ns), GL.tms(W, ns), GL.MEM(W, ns), GL.TL(W, ns, hs)))
  +e5 = Equal.cong(List<&1, Ustar.Tm>, L, z => Tar.wc_go(Nat.add(TG, 1n+Q), Tar.wc_turn(Tar.first_batch(z, c), O0, W, th), W, th), M.tup(List.reverse(&2, M.TmD, A)), M.tup(GL.tms(W, ns)), em)
  +e6 = Equal.cong(Array<U32>, L, z => Tar.wc_go(Nat.add(TG, 1n+Q), Tar.wc_turn(Tar.fill_start(M.gup(g), Words.Sink{z, Tar.batch_cap(D), 0}, 0, 0, 0, c), O0, W, th), W, th), Array.new(U32, U32.to_nat(D), 0), Arr.AR.toArr(Pk.Zt(U32.to_nat(D))), Pk.Zt.new(U32.to_nat(D)))
  +e7 = G3L.GZL(vb, ot, hot, nb, d0(W, th), g, [], 0, 0, 0, 0, level, D, P, O0, W, th, 1n+Q, Lk.Bd(23n), 1n+Arr.AR.P2(24n), Lk.Bd(29n), {==}, CF.hd(th), CF.h2(th), CF.d31(th), G1.d12(th), G1.d30(th), hk, {==}, {==})
  +e8 = Equal.cong(U32, L, z => List.reverse(&2, U32, Lk.rev_onto(R.sink_onto(Gz.trailer(Words.sink_new(), CR, z), []), Lk.rev_onto(Cn.catb(R.stream_parts(level, bsT(nb, W, th), [], []), []), O0))), totT(nb, W, th), LA, TOTEQ(W, th, nb, hk, hW))
  +e9 = FINN(nb, W, th, level, LA, hk)
  +X0 = Tar.wc_go(F, Tar.wc_turn(Tar.create_start(ns, True{}, vb, ot, level), [], W, th), W, th)
  +X1 = Tar.wc_go((1n+Nat.add(NL, 2n+Nat.add(TG, 1n+Q))), Tar.wc_turn(Tar.create_start(ns, True{}, vb, ot, level), [], W, th), W, th)
  +X2 = Tar.wc_go(Nat.add(NL, 2n+Nat.add(TG, 1n+Q)), Tar.wc_turn(Tar.man_next(ns, [], c), [], W, th), W, th)
  +X3 = Tar.wc_go(2n+Nat.add(TG, 1n+Q), Tar.wc_turn(Tar.man_next([], M.tup(A), c), [], W, th), W, th)
  +X4 = Tar.wc_go(1n+Nat.add(TG, 1n+Q), Tar.wc_turn(Tar.begin_body(True{}, M.tup(List.reverse(&2, M.TmD, A)), c), [], W, th), W, th)
  +X5 = Tar.wc_go(Nat.add(TG, 1n+Q), Tar.wc_turn(Tar.first_batch(M.tup(List.reverse(&2, M.TmD, A)), c), O0, W, th), W, th)
  +X6 = Tar.wc_go(Nat.add(TG, 1n+Q), Tar.wc_turn(Tar.first_batch(M.tup(GL.tms(W, ns)), c), O0, W, th), W, th)
  +X7 = G3.ms(vb, ot, hot, g, [], 0, 0, 0, level, D, P, O0, W, th, Nat.add(TG, 1n+Q))
  +X8 = G3.mr(nb, g, [], 0, 0, 0, level, D, P, O0, W)
  +X9 = List.reverse(&2, U32, Lk.rev_onto(R.sink_onto(Gz.trailer(Words.sink_new(), CR, LA), []), Lk.rev_onto(Cn.catb(R.stream_parts(level, bsT(nb, W, th), [], []), []), O0)))
  +X10 = R.gz_stream(level, CR, bsT(nb, W, th), LA)
  Equal.trans(L, X0, X1, X10, e0, Equal.trans(L, X1, X2, X10, e1, Equal.trans(L, X2, X3, X10, e2, Equal.trans(L, X3, X4, X10, e3,
    Equal.trans(L, X4, X5, X10, e4, Equal.trans(L, X5, X6, X10, e5, Equal.trans(L, X6, X7, X10, e6, Equal.trans(L, X7, X8, X10, e7,
      Equal.trans(L, X8, X9, X10, e8, e9)))))))))
