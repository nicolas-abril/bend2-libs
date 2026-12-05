# tar cz's create loop, part 3: the batches on the machine. A batch's fill
# (fs2 FS), then the last batch's parts and trailer (gzb GBT) or another's
# parts, its carried window (cc2 D1) and the next batch's start (gzb GBF),
# whose window is the next history's (st.win). Its parts are the model's
# (st.mb), so the last batch's run writes the model's stream part and
# trailer (GZT); gzl4 runs the loop.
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

# A batch after its fill
# ----------------------

def bt2(+vb: Bool, +ot: String, +hot: {String.eq(ot, "/dev/stdout") == False{} : Bool}, d: Bool, +g: M.GsD, +a: List<&2, U32>, +p: U32, +k: Nat, +level: U32, +dep: U32, +pay: U32, +dc: U32, +crc: U32, +total: U32, +out: List<&2, U32>, +W: List<&2, Tar.Wf>, +th: U32, +q: Nat, ed: {d == True{} : Bool})
    -> {F2.FR(vb, ot, hot, M.PfR{g, a, p, d, k}, True{}, level, dep, pay, dc, crc, total, out, W, th, Nat.add(EM.pn(GB.bps(dep, a, dc, p, level, True{})), 2n+q)) == List.reverse(&2, U32, Lk.rev_onto(R.sink_onto(Gz.trailer(Words.sink_new(), GB.bcv(dep, a, dc, p, crc), (total + (p - dc : U32) : U32)), []), EM.pso(GB.bps(dep, a, dc, p, level, True{}), out))) : List<&2, U32>}:
  match d:
    case True{}:
      GB.GBT(vb, ot, hot, g, a, p, k, level, dep, pay, dc, crc, total, out, W, th, q)
    case False{}:
      Arr.C1.Bool.clash.ft({F2.FR(vb, ot, hot, M.PfR{g, a, p, False{}, k}, True{}, level, dep, pay, dc, crc, total, out, W, th, Nat.add(EM.pn(GB.bps(dep, a, dc, p, level, True{})), 2n+q)) == List.reverse(&2, U32, Lk.rev_onto(R.sink_onto(Gz.trailer(Words.sink_new(), GB.bcv(dep, a, dc, p, crc), (total + (p - dc : U32) : U32)), []), EM.pso(GB.bps(dep, a, dc, p, level, True{}), out))) : List<&2, U32>}, ed)

# the last batch
def BTr(+vb: Bool, +ot: String, +hot: {String.eq(ot, "/dev/stdout") == False{} : Bool}, r: M.PfR, +level: U32, +dep: U32, +pay: U32, +dc: U32, +crc: U32, +total: U32, +out: List<&2, U32>, +W: List<&2, Tar.Wf>, +th: U32, +q: Nat, +ed: {M.pf.done(r) == True{} : Bool})
    -> {F2.FR(vb, ot, hot, r, True{}, level, dep, pay, dc, crc, total, out, W, th, Nat.add(EM.pn(GB.bps(dep, M.pf.acc(r), dc, M.pf.pos(r), level, True{})), 2n+q)) == List.reverse(&2, U32, Lk.rev_onto(R.sink_onto(Gz.trailer(Words.sink_new(), GB.bcv(dep, M.pf.acc(r), dc, M.pf.pos(r), crc), (total + (M.pf.pos(r) - dc : U32) : U32)), []), EM.pso(GB.bps(dep, M.pf.acc(r), dc, M.pf.pos(r), level, True{}), out))) : List<&2, U32>}:
  match r:
    case M.PfR{+g, +a, +p, +d, +k}:
      -L = List<&2, U32>
      Equal.trans(L, F2.FR(vb, ot, hot, M.PfR{g, a, p, d, k}, True{}, level, dep, pay, dc, crc, total, out, W, th, Nat.add(EM.pn(GB.bps(dep, M.pf.acc(M.PfR{g, a, p, d, k}), dc, M.pf.pos(M.PfR{g, a, p, d, k}), level, True{})), 2n+q)), F2.FR(vb, ot, hot, M.PfR{g, a, p, d, k}, True{}, level, dep, pay, dc, crc, total, out, W, th, Nat.add(EM.pn(GB.bps(dep, a, dc, p, level, True{})), 2n+q)), List.reverse(&2, U32, Lk.rev_onto(R.sink_onto(Gz.trailer(Words.sink_new(), GB.bcv(dep, M.pf.acc(M.PfR{g, a, p, d, k}), dc, M.pf.pos(M.PfR{g, a, p, d, k}), crc), (total + (M.pf.pos(M.PfR{g, a, p, d, k}) - dc : U32) : U32)), []), EM.pso(GB.bps(dep, M.pf.acc(M.PfR{g, a, p, d, k}), dc, M.pf.pos(M.PfR{g, a, p, d, k}), level, True{}), out))),
        Equal.cong(Nat, L, z => F2.FR(vb, ot, hot, M.PfR{g, a, p, d, k}, True{}, level, dep, pay, dc, crc, total, out, W, th, z), Nat.add(EM.pn(GB.bps(dep, M.pf.acc(M.PfR{g, a, p, d, k}), dc, M.pf.pos(M.PfR{g, a, p, d, k}), level, True{})), 2n+q), Nat.add(EM.pn(GB.bps(dep, a, dc, p, level, True{})), 2n+q), {==}),
        Equal.trans(L, F2.FR(vb, ot, hot, M.PfR{g, a, p, d, k}, True{}, level, dep, pay, dc, crc, total, out, W, th, Nat.add(EM.pn(GB.bps(dep, a, dc, p, level, True{})), 2n+q)), List.reverse(&2, U32, Lk.rev_onto(R.sink_onto(Gz.trailer(Words.sink_new(), GB.bcv(dep, a, dc, p, crc), (total + (p - dc : U32) : U32)), []), EM.pso(GB.bps(dep, a, dc, p, level, True{}), out))), List.reverse(&2, U32, Lk.rev_onto(R.sink_onto(Gz.trailer(Words.sink_new(), GB.bcv(dep, M.pf.acc(M.PfR{g, a, p, d, k}), dc, M.pf.pos(M.PfR{g, a, p, d, k}), crc), (total + (M.pf.pos(M.PfR{g, a, p, d, k}) - dc : U32) : U32)), []), EM.pso(GB.bps(dep, M.pf.acc(M.PfR{g, a, p, d, k}), dc, M.pf.pos(M.PfR{g, a, p, d, k}), level, True{}), out))), bt2(vb, ot, hot, d, g, a, p, k, level, dep, pay, dc, crc, total, out, W, th, q, ed), {==}))

def bf2(+vb: Bool, +ot: String, +hot: {String.eq(ot, "/dev/stdout") == False{} : Bool}, d: Bool, +g: M.GsD, +a: List<&2, U32>, +p: U32, +k: Nat, +level: U32, +dep: U32, +pay: U32, +dc: U32, +crc: U32, +total: U32, +out: List<&2, U32>, +W: List<&2, Tar.Wf>, +th: U32, +q: Nat,
    +hD: {Nat.is_lt(12n, U32.to_nat(dep)) == True{} : Bool}, +hd: {Nat.is_lt(U32.to_nat(dep), 30n) == True{} : Bool},
    +hp: {U32.to_nat(p) == Pk.lenn(a) : Nat}, +h32: {Nat.is_lt(Pk.lenn(a), 32768n) == False{} : Bool}, +hb: {Nat.is_lt(Nat.add(Pk.lenn(a), 16n), Lk.Bd(U32.to_nat(dep))) == True{} : Bool}, +ok: {T.bytes_ok(a) == True{} : Bool},
    ed: {d == False{} : Bool})
    -> {F2.FR(vb, ot, hot, M.PfR{g, a, p, d, k}, True{}, level, dep, pay, dc, crc, total, out, W, th, Nat.add(EM.pn(GB.bps(dep, a, dc, p, level, False{})), q)) == Tar.wc_go(q, Tar.wc_turn(Tar.fill_start(M.gup(g), Words.Sink{Arr.AR.toArr(Pk.packr(U32.to_nat(dep), Lk.rev_onto(R.carry(a), []))), Tar.batch_cap(dep), 32768}, 32768, GB.bcv(dep, a, dc, p, crc), (total + (p - dc : U32) : U32), CM.cfg(vb, ot, True{}, level, dep, pay)), EM.pso(GB.bps(dep, a, dc, p, level, False{}), out), W, th), W, th) : List<&2, U32>}:
  match d:
    case True{}:
      Arr.C1.Bool.clash.tf({F2.FR(vb, ot, hot, M.PfR{g, a, p, True{}, k}, True{}, level, dep, pay, dc, crc, total, out, W, th, Nat.add(EM.pn(GB.bps(dep, a, dc, p, level, False{})), q)) == Tar.wc_go(q, Tar.wc_turn(Tar.fill_start(M.gup(g), Words.Sink{Arr.AR.toArr(Pk.packr(U32.to_nat(dep), Lk.rev_onto(R.carry(a), []))), Tar.batch_cap(dep), 32768}, 32768, GB.bcv(dep, a, dc, p, crc), (total + (p - dc : U32) : U32), CM.cfg(vb, ot, True{}, level, dep, pay)), EM.pso(GB.bps(dep, a, dc, p, level, False{}), out), W, th), W, th) : List<&2, U32>}, ed)
    case False{}:
      +D = U32.to_nat(dep)
      +rc = Lk.rev_onto(R.carry(a), [])
      GB.GBF(vb, ot, hot, g, a, p, k, level, dep, pay, dc, crc, total, out, W, th, q, rc, CC2.D1(D, hD, hd, a, p, hp, h32, hb, ok), hD, hd, CC2.D1.len(a, h32))

# a batch with another after it
def BFr(+vb: Bool, +ot: String, +hot: {String.eq(ot, "/dev/stdout") == False{} : Bool}, r: M.PfR, +level: U32, +dep: U32, +pay: U32, +dc: U32, +crc: U32, +total: U32, +out: List<&2, U32>, +W: List<&2, Tar.Wf>, +th: U32, +q: Nat,
    +hD: {Nat.is_lt(12n, U32.to_nat(dep)) == True{} : Bool}, +hd: {Nat.is_lt(U32.to_nat(dep), 30n) == True{} : Bool},
    +hp: {U32.to_nat(M.pf.pos(r)) == Pk.lenn(M.pf.acc(r)) : Nat}, +h32: {Nat.is_lt(Pk.lenn(M.pf.acc(r)), 32768n) == False{} : Bool}, +hb: {Nat.is_lt(Nat.add(Pk.lenn(M.pf.acc(r)), 16n), Lk.Bd(U32.to_nat(dep))) == True{} : Bool}, +ok: {T.bytes_ok(M.pf.acc(r)) == True{} : Bool},
    +ed: {M.pf.done(r) == False{} : Bool})
    -> {F2.FR(vb, ot, hot, r, True{}, level, dep, pay, dc, crc, total, out, W, th, Nat.add(EM.pn(GB.bps(dep, M.pf.acc(r), dc, M.pf.pos(r), level, False{})), q)) == Tar.wc_go(q, Tar.wc_turn(Tar.fill_start(M.gup(M.pf.g(r)), Words.Sink{Arr.AR.toArr(Pk.packr(U32.to_nat(dep), Lk.rev_onto(R.carry(M.pf.acc(r)), []))), Tar.batch_cap(dep), 32768}, 32768, GB.bcv(dep, M.pf.acc(r), dc, M.pf.pos(r), crc), (total + (M.pf.pos(r) - dc : U32) : U32), CM.cfg(vb, ot, True{}, level, dep, pay)), EM.pso(GB.bps(dep, M.pf.acc(r), dc, M.pf.pos(r), level, False{}), out), W, th), W, th) : List<&2, U32>}:
  match r:
    case M.PfR{+g, +a, +p, +d, +k}:
      -L = List<&2, U32>
      Equal.trans(L, F2.FR(vb, ot, hot, M.PfR{g, a, p, d, k}, True{}, level, dep, pay, dc, crc, total, out, W, th, Nat.add(EM.pn(GB.bps(dep, M.pf.acc(M.PfR{g, a, p, d, k}), dc, M.pf.pos(M.PfR{g, a, p, d, k}), level, False{})), q)), F2.FR(vb, ot, hot, M.PfR{g, a, p, d, k}, True{}, level, dep, pay, dc, crc, total, out, W, th, Nat.add(EM.pn(GB.bps(dep, a, dc, p, level, False{})), q)), Tar.wc_go(q, Tar.wc_turn(Tar.fill_start(M.gup(M.pf.g(M.PfR{g, a, p, d, k})), Words.Sink{Arr.AR.toArr(Pk.packr(U32.to_nat(dep), Lk.rev_onto(R.carry(M.pf.acc(M.PfR{g, a, p, d, k})), []))), Tar.batch_cap(dep), 32768}, 32768, GB.bcv(dep, M.pf.acc(M.PfR{g, a, p, d, k}), dc, M.pf.pos(M.PfR{g, a, p, d, k}), crc), (total + (M.pf.pos(M.PfR{g, a, p, d, k}) - dc : U32) : U32), CM.cfg(vb, ot, True{}, level, dep, pay)), EM.pso(GB.bps(dep, M.pf.acc(M.PfR{g, a, p, d, k}), dc, M.pf.pos(M.PfR{g, a, p, d, k}), level, False{}), out), W, th), W, th),
        Equal.cong(Nat, L, z => F2.FR(vb, ot, hot, M.PfR{g, a, p, d, k}, True{}, level, dep, pay, dc, crc, total, out, W, th, z), Nat.add(EM.pn(GB.bps(dep, M.pf.acc(M.PfR{g, a, p, d, k}), dc, M.pf.pos(M.PfR{g, a, p, d, k}), level, False{})), q), Nat.add(EM.pn(GB.bps(dep, a, dc, p, level, False{})), q), {==}),
        Equal.trans(L, F2.FR(vb, ot, hot, M.PfR{g, a, p, d, k}, True{}, level, dep, pay, dc, crc, total, out, W, th, Nat.add(EM.pn(GB.bps(dep, a, dc, p, level, False{})), q)), Tar.wc_go(q, Tar.wc_turn(Tar.fill_start(M.gup(g), Words.Sink{Arr.AR.toArr(Pk.packr(U32.to_nat(dep), Lk.rev_onto(R.carry(a), []))), Tar.batch_cap(dep), 32768}, 32768, GB.bcv(dep, a, dc, p, crc), (total + (p - dc : U32) : U32), CM.cfg(vb, ot, True{}, level, dep, pay)), EM.pso(GB.bps(dep, a, dc, p, level, False{}), out), W, th), W, th), Tar.wc_go(q, Tar.wc_turn(Tar.fill_start(M.gup(M.pf.g(M.PfR{g, a, p, d, k})), Words.Sink{Arr.AR.toArr(Pk.packr(U32.to_nat(dep), Lk.rev_onto(R.carry(M.pf.acc(M.PfR{g, a, p, d, k})), []))), Tar.batch_cap(dep), 32768}, 32768, GB.bcv(dep, M.pf.acc(M.PfR{g, a, p, d, k}), dc, M.pf.pos(M.PfR{g, a, p, d, k}), crc), (total + (M.pf.pos(M.PfR{g, a, p, d, k}) - dc : U32) : U32), CM.cfg(vb, ot, True{}, level, dep, pay)), EM.pso(GB.bps(dep, M.pf.acc(M.PfR{g, a, p, d, k}), dc, M.pf.pos(M.PfR{g, a, p, d, k}), level, False{}), out), W, th), W, th), bf2(vb, ot, hot, d, g, a, p, k, level, dep, pay, dc, crc, total, out, W, th, q, hD, hd, hp, h32, hb, ok, ed), {==}))

# The loop
# --------

# the machine at a batch's start
def ms(+vb: Bool, +ot: String, +hot: {String.eq(ot, "/dev/stdout") == False{} : Bool}, +g: M.GsD, +H: List<&2, U32>, +dc: U32, +crc: U32, +total: U32, +level: U32, +dep: U32, +pay: U32, +out: List<&2, U32>, +W: List<&2, Tar.Wf>, +th: U32, +f: Nat) -> List<&2, U32>:
  Tar.wc_go(f, Tar.wc_turn(Tar.fill_start(M.gup(g), Words.Sink{Arr.AR.toArr(Pk.packr(U32.to_nat(dep), Lk.rev_onto(R.carry(H), []))), Tar.batch_cap(dep), dc}, dc, crc, total, CM.cfg(vb, ot, True{}, level, dep, pay)), out, W, th), W, th)

# the run's output from there: the batches' stream parts, then the trailer
def mr(+nb: Nat, +g: M.GsD, +H: List<&2, U32>, +dc: U32, +crc: U32, +total: U32, +level: U32, +dep: U32, +pay: U32, +out: List<&2, U32>, +W: List<&2, Tar.Wf>) -> List<&2, U32>:
  List.reverse(&2, U32, Lk.rev_onto(R.sink_onto(Gz.trailer(Words.sink_new(), G2.crcF(nb, g, H, dc, crc, dep, pay, W), G2.totF(nb, g, H, dc, total, pay, W)), []), Lk.rev_onto(Cn.catb(R.stream_parts(level, G2.bsF(nb, g, H, dc, pay, W), H, []), []), out)))

# the last batch
def GZT(+vb: Bool, +ot: String, +hot: {String.eq(ot, "/dev/stdout") == False{} : Bool}, +n: Nat, +g: M.GsD, +H: List<&2, U32>, +dc: U32, +crc: U32, +total: U32, +k: U32, +level: U32, +dep: U32, +pay: U32, +out: List<&2, U32>, +W: List<&2, Tar.Wf>, +th: U32, +q: Nat,+B23: Nat, +P24: Nat, +B29: Nat, 
    +eb: {M.pf.done(G1.fr(g, H, dc, pay, W)) == True{} : Bool},
    +hd: {Nat.is_lt(U32.to_nat(dep), 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+U32.to_nat(dep), 32n) == True{} : Bool}, +h31: {Nat.is_lt(2n+U32.to_nat(dep), 31n) == True{} : Bool},
    +hk: {G2.gzok(1n+n, g, H, dc, k, dep, pay, W, B23, P24, B29) == True{} : Bool}, +e23: {Lk.Bd(23n) == B23 : Nat}, +e24: {1n+Arr.AR.P2(24n) == P24 : Nat})
    -> {ms(vb, ot, hot, g, H, dc, crc, total, level, dep, pay, out, W, th, Nat.add(G2.gzt(1n+n, g, H, dc, level, dep, pay, W), q)) == mr(1n+n, g, H, dc, crc, total, level, dep, pay, out, W) : List<&2, U32>}:
  -L = List<&2, U32>
  -S = List<&1, Words.Sink>
  +r = G1.fr(g, H, dc, pay, W)
  +b = G1.pb(g, dc, pay, W)
  +a = M.pf.acc(r)
  +p = M.pf.pos(r)
  +K = M.pf.k(r)
  +d = M.pf.done(r)
  +g1 = M.pf.g(r)
  +H1 = R.push_bytes(b, H)
  +Gn = G2.gzt(n, g1, H1, 32768, level, dep, pay, W)
  +BC = GB.bcv(dep, a, dc, p, crc)
  +TT = (total + (p - dc : U32) : U32)
  +CN = G2.crcF(n, g1, H1, 32768, BC, dep, pay, W)
  +TN = G2.totF(n, g1, H1, 32768, TT, pay, W)
  +PN = EM.pn(GB.bps(dep, a, dc, p, level, True{}))
  +hb = G2.ok.bf(n, g, H, dc, k, dep, pay, W, B23, P24, B29, hk)
  +X0 = ms(vb, ot, hot, g, H, dc, crc, total, level, dep, pay, out, W, th, Nat.add(Nat.add(K, Nat.add(EM.pn(GB.bps(dep, a, dc, p, level, d)), G2.pick_n(d, Gn))), q))
  +X1 = ms(vb, ot, hot, g, H, dc, crc, total, level, dep, pay, out, W, th, Nat.add(Nat.add(K, Nat.add(PN, 2n)), q))
  +X2 = ms(vb, ot, hot, g, H, dc, crc, total, level, dep, pay, out, W, th, Nat.add(K, Nat.add(Nat.add(PN, 2n), q)))
  +X3 = ms(vb, ot, hot, g, H, dc, crc, total, level, dep, pay, out, W, th, Nat.add(K, Nat.add(PN, 2n+q)))
  +X4 = F2.FR(vb, ot, hot, r, True{}, level, dep, pay, dc, crc, total, out, W, th, Nat.add(PN, 2n+q))
  +X5 = List.reverse(&2, U32, Lk.rev_onto(R.sink_onto(Gz.trailer(Words.sink_new(), BC, TT), []), EM.pso(GB.bps(dep, a, dc, p, level, True{}), out)))
  +X6 = List.reverse(&2, U32, Lk.rev_onto(R.sink_onto(Gz.trailer(Words.sink_new(), BC, TT), []), Lk.rev_onto(Cn.catb(GB.bps(dep, a, dc, p, level, True{}), []), out)))
  +X7 = List.reverse(&2, U32, Lk.rev_onto(R.sink_onto(Gz.trailer(Words.sink_new(), BC, TT), []), Lk.rev_onto(Cn.catb(R.stream_parts(level, Con{b, []}, H, []), []), out)))
  +X8 = mr(1n+n, g, H, dc, crc, total, level, dep, pay, out, W)
  +e1 = Equal.cong(Bool, L, z => ms(vb, ot, hot, g, H, dc, crc, total, level, dep, pay, out, W, th, Nat.add(Nat.add(K, Nat.add(EM.pn(GB.bps(dep, a, dc, p, level, z)), G2.pick_n(z, Gn))), q)), d, True{}, eb)
  +e2 = Equal.cong(Nat, L, z => ms(vb, ot, hot, g, H, dc, crc, total, level, dep, pay, out, W, th, z), Nat.add(Nat.add(K, Nat.add(PN, 2n)), q), Nat.add(K, Nat.add(Nat.add(PN, 2n), q)), Arr.C4.Nat.add_assoc(K, Nat.add(PN, 2n), q))
  +e3 = Equal.cong(Nat, L, z => ms(vb, ot, hot, g, H, dc, crc, total, level, dep, pay, out, W, th, Nat.add(K, z)), Nat.add(Nat.add(PN, 2n), q), Nat.add(PN, 2n+q), Arr.C4.Nat.add_assoc(PN, 2n, q))
  +e4 = F2.FS(vb, ot, hot, 16384n, True{}, g, Lk.rev_onto(R.carry(H), []), dc, True{}, level, dep, pay, dc, crc, total, out, W, th, Nat.add(PN, 2n+q), hd, h2, G2.ok.pk(n, g, H, dc, k, dep, pay, W, B23, P24, B29, hk))
  +e5 = BTr(vb, ot, hot, r, level, dep, pay, dc, crc, total, out, W, th, q, eb)
  +e6 = Equal.cong(L, L, z => List.reverse(&2, U32, Lk.rev_onto(R.sink_onto(Gz.trailer(Words.sink_new(), BC, TT), []), z)), EM.pso(GB.bps(dep, a, dc, p, level, True{}), out), Lk.rev_onto(Cn.catb(GB.bps(dep, a, dc, p, level, True{}), []), out), EM.BR(GB.bps(dep, a, dc, p, level, True{}), out))
  +e7 = Equal.cong(S, L, z => List.reverse(&2, U32, Lk.rev_onto(R.sink_onto(Gz.trailer(Words.sink_new(), BC, TT), []), Lk.rev_onto(Cn.catb(z, []), out))), GB.bps(dep, a, dc, p, level, True{}), D.parts_list(R.batch_parts(level, R.carry(H), b, True{}), []),
    Equal.sym(S, D.parts_list(R.batch_parts(level, R.carry(H), b, True{}), []), GB.bps(dep, a, dc, p, level, True{}), G2.st.mb(True{}, g, H, dc, k, level, dep, pay, W, B23, P24, B29, h31, hb, e23, e24)))
  +e8 = Equal.cong(Bool, L, z => List.reverse(&2, U32, Lk.rev_onto(R.sink_onto(Gz.trailer(Words.sink_new(), G2.pick_u(z, BC, CN), G2.pick_u(z, TT, TN)), []), Lk.rev_onto(Cn.catb(R.stream_parts(level, Con{b, G2.pick_bs(z, G2.bsF(n, g1, H1, 32768, pay, W))}, H, []), []), out))), True{}, d, Equal.sym(Bool, d, True{}, eb))
  Equal.trans(L, X0, X1, X8, e1, Equal.trans(L, X1, X2, X8, e2, Equal.trans(L, X2, X3, X8, e3, Equal.trans(L, X3, X4, X8, e4,
    Equal.trans(L, X4, X5, X8, e5, Equal.trans(L, X5, X6, X8, e6, Equal.trans(L, X6, X7, X8, e7, e8)))))))
