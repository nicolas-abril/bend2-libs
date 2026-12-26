# verified_sound (PROOF-PLAN S6, xgs 19): decode_verified's GzOk on bytes z
# packed at any depth d with room (as rejected's) means z is a Gzip.
# decode_verified runs beside drive.bend's run of z with no drop requests
# (gy3's simulation, gy4's start); StP is gy3's StB with the stop that
# passes told apart: the drive ends RDone exactly where decode_verified's
# window has eof (PDone), every other stop of decode_verified fails its
# check (PStopV). PSD: a passing decode_verified means that run ends
# RDone; VS: gxi's source_sound on it (|z| < 2^32 < 2^63: H63).
import Base
import ../SPEC.bend as G
import ../gzip.bend as Gz
import ../reader.bend as Rr
import ../drive.bend as Dr
import ../../deflate/SPEC.bend as Sp
import ../../u64/u64.bend as U64
import ../../u64/proof/nat.bend as Nx
import ../../u64/proof/word.bend as Wx
import ../../byte-words/words.bend as Words
import ../../byte-words/lists.bend as BL
import ./gy2.bend as Y2
import ./gy3.bend as Y3
import ./gy4.bend as Y4
import ./gxi.bend as Gxi
import ../../proof-kit/gget.bend as Gg
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/nat.bend as Nt

# one request answered by both: decode_verified stops failing, the drive
# ends done, or both go on to the same request
type StP<-q: Rr.Gq, -acc: List<&2, Dr.Wv>, -base: U64.U64, -inp: Array<U32>, -T: Arr.D.BT, -d: Nat, -pe: U32, -z: List<&2, U32>, -n: U32> is Type:
  PStopV{v: Gz.Gv, hv: {Gz.dv_step(q, inp, Arr.AR.toArr(T), d, base, pe, n) == Gz.DvEnd{v} : Gz.Dvs}, hp: {Gz.passed(v) == False{} : Bool}}
  PDone{x: List<&2, Dr.Wv>, hd: {Dr.dstep(Rr.out_lim(), q, z, [], base, acc) == Dr.DEnd{x, Rr.RDone{}} : Dr.Ds}}
  PGo{q2: Rr.Gq, acc2: List<&2, Dr.Wv>, base2: U64.U64, T2: Arr.D.BT, d2: Nat, pe2: U32, hd: {Dr.dstep(Rr.out_lim(), q, z, [], base, acc) == Dr.DQ{q2, [], base2, acc2} : Dr.Ds}, hv: {Gz.dv_step(q, inp, Arr.AR.toArr(T), d, base, pe, n) == Gz.DvQ{q2, inp, Arr.AR.toArr(T2), d2, base2, pe2} : Gz.Dvs}}

def STP.bad(st: Rr.Rs, -acc: List<&2, Dr.Wv>, -base: U64.U64, -inp: Array<U32>, -T: Arr.D.BT, -d: Nat, -pe: U32, -z: List<&2, U32>, -n: U32) -> StP<Rr.GBad{st}, acc, base, inp, T, d, pe, z, n>:
  match st:
    case Rr.RBadCrc{}:
      PStopV{Gz.GzBadCrc{}, {==}, {==}}
    case Rr.RBadSize{}:
      PStopV{Gz.GzBadSize{}, {==}, {==}}
    case Rr.RGo{}:
      PStopV{Gz.GzBadData{}, {==}, {==}}
    case Rr.RFull{}:
      PStopV{Gz.GzBadData{}, {==}, {==}}
    case Rr.RIn{}:
      PStopV{Gz.GzBadData{}, {==}, {==}}
    case Rr.RDone{}:
      PStopV{Gz.GzBadData{}, {==}, {==}}
    case Rr.RBadData{}:
      PStopV{Gz.GzBadData{}, {==}, {==}}

def STP.fill(+Din: Nat, +hd: {Nat.is_lt(Din, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+Din, 32n) == True{} : Bool}, +z: List<&2, U32>, +room: {Nat.is_lt(Pk.lenn(z), Lk.Bd(Din)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(z) : Nat}, -w: Array<U32>, +off: U64.U64, +st: U32, +kk: U32, s: Rr.Gs, +acc: List<&2, Dr.Wv>, +base: U64.U64, +T: Arr.D.BT, +d: Nat, +pe: U32, sw: Sigma<&2, &2, Arr.D.BT, x => {Arr.AR.toArr(x) == w : Array<U32>}>) -> StP<Rr.GFill{w, off, st, kk, s}, acc, base, Y2.AZ(Din, z), T, d, pe, z, n>:
  match sw:
    case (+t, +h):
      %h : StP<Rr.GFill{_, off, st, kk, s}, acc, base, Y2.AZ(Din, z), T, d, pe, z, n>
      PGo{Rr.gs_fed(Dr.put_bytes(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(off)), U32.to_nat(kk)), Arr.AR.toArr(t), st), st, kk, s), acc, base, T, d, pe, {==}, Y3.FSTEP(Din, hd, h2, z, room, n, hn, t, off, st, kk, s, Arr.AR.toArr(T), d, base, pe)}

def STP.w2(+t: Arr.D.BT, +m: U32, s: Rr.Gs, -inp: Array<U32>, +acc: List<&2, Dr.Wv>, +base: U64.U64, +T: Arr.D.BT, +d: Nat, +pe: U32, -z: List<&2, U32>, +n: U32, wr: Y3.Wr<Gz.dv_win(U64.le(U64.add_u32(base, m), U64.from_u32(1073741824)), Arr.AR.toArr(t), m, False{}, s, inp, Arr.AR.toArr(T), d, base, pe), Rr.gs_next(Arr.AR.toArr(t), s, Rr.drop_for(m, 4294967295)), U64.add_u32(base, Rr.drop_for(m, 4294967295)), inp>) -> StP<Rr.GWin{Arr.AR.toArr(t), m, False{}, s}, acc, base, inp, T, d, pe, z, n>:
  match wr:
    case Y3.WBad{+h}:
      PStopV{Gz.GzBadData{}, h, {==}}
    case Y3.WGo{+T2, +D2, +p2, +h}:
      PGo{Rr.gs_next(Arr.AR.toArr(t), s, Rr.drop_for(m, 4294967295)), Dr.Wv{base, Y3.wbs(t, m)} <> acc, U64.add_u32(base, Rr.drop_for(m, 4294967295)), T2, D2, p2, Y3.DWT(t, m, False{}, s, base, acc, Rr.out_lim()), h}

def STP.win(eof: Bool, -w: Array<U32>, +m: U32, s: Rr.Gs, +Din: Nat, +z: List<&2, U32>, +n: U32, +acc: List<&2, Dr.Wv>, +base: U64.U64, +T: Arr.D.BT, +d: Nat, +pe: U32, sw: Sigma<&2, &2, Arr.D.BT, x => {Arr.AR.toArr(x) == w : Array<U32>}>) -> StP<Rr.GWin{w, m, eof, s}, acc, base, Y2.AZ(Din, z), T, d, pe, z, n>:
  match eof:
    case True{}:
      match sw:
        case (+t, +h):
          %h : StP<Rr.GWin{_, m, True{}, s}, acc, base, Y2.AZ(Din, z), T, d, pe, z, n>
          PDone{Dr.Wv{base, Y3.wbs(t, m)} <> acc, Y3.DWT(t, m, True{}, s, base, acc, Rr.out_lim())}
    case False{}:
      match sw:
        case (+t, +h):
          %h : StP<Rr.GWin{_, m, False{}, s}, acc, base, Y2.AZ(Din, z), T, d, pe, z, n>
          STP.w2(t, m, s, Y2.AZ(Din, z), acc, base, T, d, pe, z, n, Y3.WSTEP(U64.le(U64.add_u32(base, m), U64.from_u32(1073741824)), t, m, s, Y2.AZ(Din, z), T, d, base, pe))

def STEPP(q: Rr.Gq, +acc: List<&2, Dr.Wv>, +base: U64.U64, +Din: Nat, +hd: {Nat.is_lt(Din, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+Din, 32n) == True{} : Bool}, +z: List<&2, U32>, +room: {Nat.is_lt(Pk.lenn(z), Lk.Bd(Din)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(z) : Nat}, +T: Arr.D.BT, +d: Nat, +pe: U32) -> StP<q, acc, base, Y2.AZ(Din, z), T, d, pe, z, n>:
  match q:
    case Rr.GBad{st}:
      STP.bad(st, acc, base, Y2.AZ(Din, z), T, d, pe, z, n)
    case Rr.GYield{s}:
      PGo{Rr.gs_go(s), acc, base, T, d, pe, {==}, {==}}
    case Rr.GFill{w, +off, +st, +kk, s}:
      STP.fill(Din, hd, h2, z, room, n, hn, w, off, st, kk, s, acc, base, T, d, pe, Gg.TOFS(w))
    case Rr.GWin{w, +m, eof, s}:
      STP.win(eof, w, m, s, Din, z, n, acc, base, T, d, pe, Gg.TOFS(w))

# the drive one step on: done after it
def PSG(+g: Nat, -q: Rr.Gq, +acc: List<&2, Dr.Wv>, +base: U64.U64, +z: List<&2, U32>, -q2: Rr.Gq, +acc2: List<&2, Dr.Wv>, +base2: U64.U64, +hdd: {Dr.dstep(Rr.out_lim(), q, z, [], base, acc) == Dr.DQ{q2, [], base2, acc2} : Dr.Ds},
    r: Sigma<&2, &2, List<&2, Dr.Wv>, ws => {Dr.drive(g, Dr.DQ{q2, [], base2, acc2}, z, Rr.out_lim()) == Dr.Dv{ws, Rr.RDone{}} : Dr.Dv}>) -> Sigma<&2, &2, List<&2, Dr.Wv>, ws => {Dr.drive(1n+g, Dr.DQ{q, [], base, acc}, z, Rr.out_lim()) == Dr.Dv{ws, Rr.RDone{}} : Dr.Dv}>:
  match r:
    case (+ws, +e):
      (ws, Equal.trans(Dr.Dv, Dr.drive(g, Dr.dstep(Rr.out_lim(), q, z, [], base, acc), z, Rr.out_lim()), Dr.drive(g, Dr.DQ{q2, [], base2, acc2}, z, Rr.out_lim()), Dr.Dv{ws, Rr.RDone{}},
        Equal.cong(Dr.Ds, Dr.Dv, y => Dr.drive(g, y, z, Rr.out_lim()), Dr.dstep(Rr.out_lim(), q, z, [], base, acc), Dr.DQ{q2, [], base2, acc2}, hdd), e))

# Exported: decode_verified's run passes only if the drive beside it ends
# done (with the same fuel)
def PSD(+f: Nat, -q: Rr.Gq, +acc: List<&2, Dr.Wv>, +base: U64.U64, +Din: Nat, +hd: {Nat.is_lt(Din, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+Din, 32n) == True{} : Bool}, +z: List<&2, U32>, +room: {Nat.is_lt(Pk.lenn(z), Lk.Bd(Din)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(z) : Nat}, +T: Arr.D.BT, +d: Nat, +pe: U32,
    +hp: {Gz.passed(Gz.dv_go(f, Gz.DvQ{q, Y2.AZ(Din, z), Arr.AR.toArr(T), d, base, pe}, n)) == True{} : Bool}, w: StP<q, acc, base, Y2.AZ(Din, z), T, d, pe, z, n>) -> Sigma<&2, &2, List<&2, Dr.Wv>, ws => {Dr.drive(f, Dr.DQ{q, [], base, acc}, z, Rr.out_lim()) == Dr.Dv{ws, Rr.RDone{}} : Dr.Dv}>:
  match f:
    case 0n:
      Nt.clash.ft(Sigma<&2, &2, List<&2, Dr.Wv>, ws => {Dr.drive(0n, Dr.DQ{q, [], base, acc}, z, Rr.out_lim()) == Dr.Dv{ws, Rr.RDone{}} : Dr.Dv}>, hp)
    case 1n+(+g):
      match w:
        case PStopV{v, +hv, +hpv}:
          +e = Equal.trans(Bool, Gz.passed(Gz.dv_go(g, Gz.dv_step(q, Y2.AZ(Din, z), Arr.AR.toArr(T), d, base, pe, n), n)), Gz.passed(v), False{},
            Equal.trans(Bool, Gz.passed(Gz.dv_go(g, Gz.dv_step(q, Y2.AZ(Din, z), Arr.AR.toArr(T), d, base, pe, n), n)), Gz.passed(Gz.dv_go(g, Gz.DvEnd{v}, n)), Gz.passed(v),
              Equal.cong(Gz.Dvs, Bool, x => Gz.passed(Gz.dv_go(g, x, n)), Gz.dv_step(q, Y2.AZ(Din, z), Arr.AR.toArr(T), d, base, pe, n), Gz.DvEnd{v}, hv),
              Equal.cong(Gz.Gv, Bool, x => Gz.passed(x), Gz.dv_go(g, Gz.DvEnd{v}, n), v, Y3.DGE(g, v, n))),
            hpv)
          Nt.clash.ft(Sigma<&2, &2, List<&2, Dr.Wv>, ws => {Dr.drive(1n+g, Dr.DQ{q, [], base, acc}, z, Rr.out_lim()) == Dr.Dv{ws, Rr.RDone{}} : Dr.Dv}>,
            Equal.trans(Bool, False{}, Gz.passed(Gz.dv_go(g, Gz.dv_step(q, Y2.AZ(Din, z), Arr.AR.toArr(T), d, base, pe, n), n)), True{}, Equal.sym(Bool, Gz.passed(Gz.dv_go(g, Gz.dv_step(q, Y2.AZ(Din, z), Arr.AR.toArr(T), d, base, pe, n), n)), False{}, e), hp))
        case PDone{+x, +hdd}:
          (List.reverse(&2, Dr.Wv, x), Equal.trans(Dr.Dv, Dr.drive(g, Dr.dstep(Rr.out_lim(), q, z, [], base, acc), z, Rr.out_lim()), Dr.drive(g, Dr.DEnd{x, Rr.RDone{}}, z, Rr.out_lim()), Dr.Dv{List.reverse(&2, Dr.Wv, x), Rr.RDone{}},
            Equal.cong(Dr.Ds, Dr.Dv, y => Dr.drive(g, y, z, Rr.out_lim()), Dr.dstep(Rr.out_lim(), q, z, [], base, acc), Dr.DEnd{x, Rr.RDone{}}, hdd),
            Y3.DRE(g, x, Rr.RDone{}, z, Rr.out_lim())))
        case PGo{q2, +acc2, +base2, +T2, +d2, +pe2, +hdd, +hvv}:
          +hp2 = Equal.trans(Bool, Gz.passed(Gz.dv_go(g, Gz.DvQ{q2, Y2.AZ(Din, z), Arr.AR.toArr(T2), d2, base2, pe2}, n)), Gz.passed(Gz.dv_go(g, Gz.dv_step(q, Y2.AZ(Din, z), Arr.AR.toArr(T), d, base, pe, n), n)), True{},
            Equal.cong(Gz.Dvs, Bool, y => Gz.passed(Gz.dv_go(g, y, n)), Gz.DvQ{q2, Y2.AZ(Din, z), Arr.AR.toArr(T2), d2, base2, pe2}, Gz.dv_step(q, Y2.AZ(Din, z), Arr.AR.toArr(T), d, base, pe, n), Equal.sym(Gz.Dvs, Gz.dv_step(q, Y2.AZ(Din, z), Arr.AR.toArr(T), d, base, pe, n), Gz.DvQ{q2, Y2.AZ(Din, z), Arr.AR.toArr(T2), d2, base2, pe2}, hvv)), hp)
          PSG(g, q, acc, base, z, q2, acc2, base2, hdd, PSD(g, q2, acc2, base2, Din, hd, h2, z, room, n, hn, T2, d2, pe2, hp2, STEPP(q2, acc2, base2, Din, hd, h2, z, room, n, hn, T2, d2, pe2)))

# |z| < 2^63 for z of a U32 length
def H63(+z: List<&2, U32>, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(z) : Nat}) -> {Nat.is_lt(Pk.lenn(z), U64.up(63n, 1n)) == True{} : Bool}:
  +a = Nx.LT2(32n, 0n, U32.to_nat(n), U64.up(31n, 1n), Wx.uval(n), Nx.pos0(31n))
  +e1 = Equal.trans(Nat, Nat.add(U64.up(32n, 0n), U32.to_nat(n)), U32.to_nat(n), Pk.lenn(z), Equal.cong(Nat, Nat, x => Nat.add(x, U32.to_nat(n)), U64.up(32n, 0n), 0n, Nx.up0(32n)), hn)
  +e2 = Equal.trans(Nat, U64.up(32n, U64.up(31n, 1n)), U64.up(Nat.add(32n, 31n), 1n), U64.up(63n, 1n), Nx.upa(32n, 31n, 1n), Equal.cong(Nat, Nat, x => U64.up(x, 1n), Nat.add(32n, 31n), 63n, {==}))
  Equal.trans(Bool, Nat.is_lt(Pk.lenn(z), U64.up(63n, 1n)), Nat.is_lt(Nat.add(U64.up(32n, 0n), U32.to_nat(n)), U64.up(32n, U64.up(31n, 1n))), True{},
    Equal.trans(Bool, Nat.is_lt(Pk.lenn(z), U64.up(63n, 1n)), Nat.is_lt(Nat.add(U64.up(32n, 0n), U32.to_nat(n)), U64.up(63n, 1n)), Nat.is_lt(Nat.add(U64.up(32n, 0n), U32.to_nat(n)), U64.up(32n, U64.up(31n, 1n))),
      Equal.cong(Nat, Bool, x => Nat.is_lt(x, U64.up(63n, 1n)), Pk.lenn(z), Nat.add(U64.up(32n, 0n), U32.to_nat(n)), Equal.sym(Nat, Nat.add(U64.up(32n, 0n), U32.to_nat(n)), Pk.lenn(z), e1)),
      Equal.cong(Nat, Bool, x => Nat.is_lt(Nat.add(U64.up(32n, 0n), U32.to_nat(n)), x), U64.up(63n, 1n), U64.up(32n, U64.up(31n, 1n)), Equal.sym(Nat, U64.up(32n, U64.up(31n, 1n)), U64.up(63n, 1n), e2))),
    a)

# a done run of decode_verified's drive: source_sound
def VS2(+z: List<&2, U32>, +isb: {Sp.is_bytes(z) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(z) : Nat}, +F: Nat,
    r: Sigma<&2, &2, List<&2, Dr.Wv>, ws => {Dr.drive(F, Dr.DQ{Y4.q0(z, n), [], U64.zero(), []}, z, Rr.out_lim()) == Dr.Dv{ws, Rr.RDone{}} : Dr.Dv}>) -> Sigma<&2, &2, List<&2, U32>, out => G.Gzip<z, out>>:
  match r:
    case (+ws, +e):
      Gxi.SRC(z, isb, H63(z, n, hn), [], 18n, 1048576, 18n, Y4.INP(z), F, ws, Equal.trans(Dr.Dv, Dr.run(F, z, [], 18n, 1048576, 18n), Dr.drive(F, Dr.DQ{Y4.q0(z, n), [], U64.zero(), []}, z, Rr.out_lim()), Dr.Dv{ws, Rr.RDone{}}, Y4.RQ(F, z, n, hn), e))

# Exported: verified_sound
def VS(+z: List<&2, U32>, +isb: {Sp.is_bytes(z) == True{} : Bool}, +okz: {BL.large(z) == True{} : Bool}, +d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hL: {Nat.is_lt(Nat.add(Pk.lenn(z), 8n), Lk.Bd(d)) == True{} : Bool}, -a: Array<U32>, +m: U32,
    +hv: {Gz.decode_verified(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(z, []))), BL.len(z)) == Gz.GzOk{a, m} : Gz.Gv}) -> Sigma<&2, &2, List<&2, U32>, out => G.Gzip<z, out>>:
  +n = BL.len(z)
  +hd = Nt.lt.addr(2n, d, 32n, h2)
  +hn = Lk.OUT.n(z, okz)
  +room = Arr.V.Lt.mono(Pk.lenn(z), 8n, Lk.Bd(d), hL)
  +s = Y4.l32v(Words.le32_at(Y2.AZ(d, z), (n - 4 : U32)))
  +D = Y4.d0(s, n)
  +F = Gz.dv_fuel(n)
  +hp = Equal.trans(Bool, Gz.passed(Gz.dv_go(F, Gz.DvQ{Y4.q0(z, n), Y2.AZ(d, z), Arr.AR.toArr(Pk.Zt(D)), D, U64.zero(), 0}, n)), Gz.passed(Gz.decode_verified(Y2.AZ(d, z), n)), True{},
    Equal.cong(Gz.Gv, Bool, g => Gz.passed(g), Gz.dv_go(F, Gz.DvQ{Y4.q0(z, n), Y2.AZ(d, z), Arr.AR.toArr(Pk.Zt(D)), D, U64.zero(), 0}, n), Gz.decode_verified(Y2.AZ(d, z), n),
      Equal.sym(Gz.Gv, Gz.decode_verified(Y2.AZ(d, z), n), Gz.dv_go(F, Gz.DvQ{Y4.q0(z, n), Y2.AZ(d, z), Arr.AR.toArr(Pk.Zt(D)), D, U64.zero(), 0}, n), Y4.ST(d, hd, h2, z, room, n, hn, s, Y4.L32K(Pk.packr(d, Lk.rev_onto(z, [])), (n - 4 : U32))))),
    Equal.cong(Gz.Gv, Bool, g => Gz.passed(g), Gz.decode_verified(Y2.AZ(d, z), n), Gz.GzOk{a, m}, hv))
  VS2(z, isb, n, hn, F, PSD(F, Y4.q0(z, n), [], U64.zero(), d, hd, h2, z, room, n, hn, Pk.Zt(D), D, 0, hp, STEPP(Y4.q0(z, n), [], U64.zero(), d, hd, h2, z, room, n, hn, Pk.Zt(D), D, 0)))
