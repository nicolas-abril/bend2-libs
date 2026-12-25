# decode_verified simulates the drive over a good file: run side by side
# from the same request, when the drive reads out (ok), decode_verified
# ends with out packed at depth_for(|out|) (SG). The windows' checks need
# the drive's later steps (a window is right only if the run ends ok), so
# SG also returns all_ok of the windows so far, and the invariant holds
# under all_ok (imp(all_ok, inv)).
import Base
import ../gzip.bend as Gz
import ../reader.bend as Rr
import ../drive.bend as Dr
import ../../u64/u64.bend as U64
import ../../byte-words/words.bend as Words
import ../../byte-words/lists.bend as BL
import ./gy0.bend as Y0
import ./gy2.bend as Y2
import ./gy3.bend as Y3
import ./gy7.bend as Y7
import ./gy10.bend as Y10
import ./gy11.bend as Y11
import ./gy13.bend as Y13
import ../../proof-kit/gget.bend as Gg
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/nat.bend as Nt

def inv(+out: List<&2, U32>, +d: Nat, +base: U64.U64, +pe: U32) -> Bool:
  Bool.and(Bool.not(Nat.is_lt(Pk.lenn(out), U32.to_nat(pe))), Bool.and(Bool.not(Nat.is_lt(U32.to_nat(pe), U64.to_nat(base))), Bool.and(Bool.not(Nat.is_lt(Y13.TT(out), d)), Bool.and(Nat.is_lt(U32.to_nat(pe), Lk.Bd(d)), Bool.and(Nat.is_lt(d, 32n), Nat.is_lt(2n+d, 32n))))))

def imp(a: Bool, +b: Bool) -> Bool:
  match a:
    case True{}:
      b
    case False{}:
      True{}

def NT(+x: Bool, +h: {x == False{} : Bool}) -> {Bool.not(x) == True{} : Bool}:
  match x:
    case True{}:
      Nt.clash.ft({Bool.not(True{}) == True{} : Bool}, Equal.sym(Bool, True{}, False{}, h))
    case False{}:
      {==}

def AND2(+a: Bool, +b: Bool, +ha: {a == True{} : Bool}, +hb: {b == True{} : Bool}) -> {Bool.and(a, b) == True{} : Bool}:
  match a:
    case True{}:
      hb
    case False{}:
      Nt.clash.ft({Bool.and(False{}, b) == True{} : Bool}, ha)

def INVX(+out: List<&2, U32>, +d: Nat, +base: U64.U64, +pe: U32, +h: {inv(out, d, base, pe) == True{} : Bool}) -> Y13.Iv<out, d, base, pe>:
  +x1 = Nat.is_lt(Pk.lenn(out), U32.to_nat(pe))
  +x2 = Nat.is_lt(U32.to_nat(pe), U64.to_nat(base))
  +x3 = Nat.is_lt(Y13.TT(out), d)
  +x4 = Nat.is_lt(U32.to_nat(pe), Lk.Bd(d))
  +x5 = Nat.is_lt(d, 32n)
  +x6 = Nat.is_lt(2n+d, 32n)
  +r2 = Bool.and(Bool.not(x2), Bool.and(Bool.not(x3), Bool.and(x4, Bool.and(x5, x6))))
  +r3 = Bool.and(Bool.not(x3), Bool.and(x4, Bool.and(x5, x6)))
  +r4 = Bool.and(x4, Bool.and(x5, x6))
  +r5 = Bool.and(x5, x6)
  +h2 = Y7.ANDR(Bool.not(x1), r2, h)
  +h3 = Y7.ANDR(Bool.not(x2), r3, h2)
  +h4 = Y7.ANDR(Bool.not(x3), r4, h3)
  +h5 = Y7.ANDR(x4, r5, h4)
  Y13.Iv{Y10.NOTT(x1, Y7.ANDL(Bool.not(x1), r2, h)), Y10.NOTT(x2, Y7.ANDL(Bool.not(x2), r3, h2)), Y10.NOTT(x3, Y7.ANDL(Bool.not(x3), r4, h3)), Y7.ANDL(x4, r5, h4), Y7.ANDL(x5, x6, h5), Y7.ANDR(x5, x6, h5)}

def INVB(+out: List<&2, U32>, +d: Nat, +base: U64.U64, +pe: U32, +iv: Y13.Iv<out, d, base, pe>) -> {inv(out, d, base, pe) == True{} : Bool}:
  match iv:
    case Y13.Iv{+hPo, +hBP, +hdT, +hPd, +hd, +h2}:
      +x1 = Nat.is_lt(Pk.lenn(out), U32.to_nat(pe))
      +x2 = Nat.is_lt(U32.to_nat(pe), U64.to_nat(base))
      +x3 = Nat.is_lt(Y13.TT(out), d)
      +x4 = Nat.is_lt(U32.to_nat(pe), Lk.Bd(d))
      +x5 = Nat.is_lt(d, 32n)
      +x6 = Nat.is_lt(2n+d, 32n)
      AND2(Bool.not(x1), Bool.and(Bool.not(x2), Bool.and(Bool.not(x3), Bool.and(x4, Bool.and(x5, x6)))), NT(x1, hPo),
        AND2(Bool.not(x2), Bool.and(Bool.not(x3), Bool.and(x4, Bool.and(x5, x6))), NT(x2, hBP),
          AND2(Bool.not(x3), Bool.and(x4, Bool.and(x5, x6)), NT(x3, hdT),
            AND2(x4, Bool.and(x5, x6), hPd, AND2(x5, x6, hd, h2)))))

def IMPE(+b: Bool, +x: Bool, +h: {imp(b, x) == True{} : Bool}, +hb: {b == True{} : Bool}) -> {x == True{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      Nt.clash.ft({x == True{} : Bool}, hb)

def IMPF(+b: Bool, +x: Bool, k: {b == True{} : Bool} -> {x == True{} : Bool}) -> {imp(b, x) == True{} : Bool}:
  match b:
    case True{}:
      k({==})
    case False{}:
      {==}

def pd(+f: Nat) -> Nat:
  match f:
    case 0n:
      0n
    case 1n+(+g):
      g

# what SG proves of a state
type Sr<-f: Nat, -q: Rr.Gq, -acc: List<&2, Dr.Wv>, -base: U64.U64, -out: List<&2, U32>, -inp: Array<U32>, -d: Nat, -pe: U32, -n: U32> is Data:
  Sr{ha: {Y7.all_ok(out, acc) == True{} : Bool}, he: {Gz.dv_go(f, Gz.DvQ{q, inp, Y10.A(out, d, U32.to_nat(pe)), d, base, pe}, n) == Y13.GOAL(out) : Gz.Gv}}

def Sr.a(-f: Nat, -q: Rr.Gq, -acc: List<&2, Dr.Wv>, -base: U64.U64, -out: List<&2, U32>, -inp: Array<U32>, -d: Nat, -pe: U32, -n: U32, +r: Sr<f, q, acc, base, out, inp, d, pe, n>) -> {Y7.all_ok(out, acc) == True{} : Bool}:
  match r:
    case Sr{+ha, +he}:
      ha

def Sr.e(-f: Nat, -q: Rr.Gq, -acc: List<&2, Dr.Wv>, -base: U64.U64, -out: List<&2, U32>, -inp: Array<U32>, -d: Nat, -pe: U32, -n: U32, +r: Sr<f, q, acc, base, out, inp, d, pe, n>) -> {Gz.dv_go(f, Gz.DvQ{q, inp, Y10.A(out, d, U32.to_nat(pe)), d, base, pe}, n) == Y13.GOAL(out) : Gz.Gv}:
  match r:
    case Sr{+ha, +he}:
      he

# one step of both, from q with fuel f
type StG<-q: Rr.Gq, -f: Nat, -acc: List<&2, Dr.Wv>, -base: U64.U64, -out: List<&2, U32>, -inp: Array<U32>, -d: Nat, -pe: U32, -z: List<&2, U32>, -n: U32> is Type:
  GDead{h: {False{} == True{} : Bool}}
  GEnd{ha: {Y7.all_ok(out, acc) == True{} : Bool}, hv: {Gz.dv_step(q, inp, Y10.A(out, d, U32.to_nat(pe)), d, base, pe, n) == Gz.DvEnd{Y13.GOAL(out)} : Gz.Dvs}}
  GGo{q2: Rr.Gq, acc2: List<&2, Dr.Wv>, base2: U64.U64, d2: Nat, pe2: U32, hv: {Y7.all_ok(out, acc2) == True{} : Bool} -> {Gz.dv_step(q, inp, Y10.A(out, d, U32.to_nat(pe)), d, base, pe, n) == Gz.DvQ{q2, inp, Y10.A(out, d2, U32.to_nat(pe2)), d2, base2, pe2} : Gz.Dvs}, hb: {Y7.all_ok(out, acc2) == True{} : Bool} -> {Y7.all_ok(out, acc) == True{} : Bool}, hok2: {Dr.ok(out, Dr.drive(pd(f), Dr.DQ{q2, [], base2, acc2}, z, Rr.out_lim())) == True{} : Bool}, hq2: {Y11.qok(q2) == True{} : Bool}, hinv2: {imp(Y7.all_ok(out, acc2), inv(out, d2, base2, pe2)) == True{} : Bool}}

def okD(+out: List<&2, U32>, +g: Nat, +x: List<&2, Dr.Wv>, -st: Rr.Rs, +z: List<&2, U32>, +h: {Dr.ok(out, Dr.drive(g, Dr.DEnd{x, st}, z, Rr.out_lim())) == True{} : Bool}) -> {Dr.ok(out, Dr.Dv{List.reverse(&2, Dr.Wv, x), st}) == True{} : Bool}:
  Equal.trans(Bool, Dr.ok(out, Dr.Dv{List.reverse(&2, Dr.Wv, x), st}), Dr.ok(out, Dr.drive(g, Dr.DEnd{x, st}, z, Rr.out_lim())), True{},
    Equal.cong(Dr.Dv, Bool, y => Dr.ok(out, y), Dr.Dv{List.reverse(&2, Dr.Wv, x), st}, Dr.drive(g, Dr.DEnd{x, st}, z, Rr.out_lim()), Equal.sym(Dr.Dv, Dr.drive(g, Dr.DEnd{x, st}, z, Rr.out_lim()), Dr.Dv{List.reverse(&2, Dr.Wv, x), st}, Y3.DRE(g, x, st, z, Rr.out_lim()))),
    h)

# a request that is damage cannot end an ok drive
def BADX(st: Rr.Rs, +out: List<&2, U32>, +acc: List<&2, Dr.Wv>, +hq: {Y11.qok(Rr.GBad{st}) == True{} : Bool}, +h: {Dr.ok(out, Dr.Dv{List.reverse(&2, Dr.Wv, acc), st}) == True{} : Bool}) -> {False{} == True{} : Bool}:
  match st:
    case Rr.RDone{}:
      hq
    case Rr.RBadCrc{}:
      h
    case Rr.RBadSize{}:
      h
    case Rr.RGo{}:
      h
    case Rr.RFull{}:
      h
    case Rr.RIn{}:
      h
    case Rr.RBadData{}:
      h

def STG.bad(st: Rr.Rs, +f: Nat, +acc: List<&2, Dr.Wv>, +base: U64.U64, +out: List<&2, U32>, -inp: Array<U32>, +d: Nat, +pe: U32, +z: List<&2, U32>, +n: U32, +hq: {Y11.qok(Rr.GBad{st}) == True{} : Bool}, +hok: {Dr.ok(out, Dr.drive(f, Dr.DQ{Rr.GBad{st}, [], base, acc}, z, Rr.out_lim())) == True{} : Bool}) -> StG<Rr.GBad{st}, f, acc, base, out, inp, d, pe, z, n>:
  match f:
    case 0n:
      GDead{hok}
    case 1n+(+g):
      GDead{BADX(st, out, acc, hq, okD(out, g, acc, st, z, hok))}

def STG.y2(-s: Rr.Gs, +g: Nat, +acc: List<&2, Dr.Wv>, +base: U64.U64, +out: List<&2, U32>, -inp: Array<U32>, +d: Nat, +pe: U32, +z: List<&2, U32>, +n: U32, +hinv: {imp(Y7.all_ok(out, acc), inv(out, d, base, pe)) == True{} : Bool}, +hok: {Dr.ok(out, Dr.drive(g, Dr.DQ{Rr.gs_go_l(s, Rr.out_lim()), [], base, acc}, z, Rr.out_lim())) == True{} : Bool}, qb: Y11.QB<Rr.gs_go_l(s, Rr.out_lim())>) -> StG<Rr.GYield{s}, 1n+g, acc, base, out, inp, d, pe, z, n>:
  match qb:
    case Y11.QB{q2, +he, +hq2}:
      GGo{q2, acc, base, d, pe,
        h => Equal.cong(Rr.Gq, Gz.Dvs, x => Gz.DvQ{x, inp, Y10.A(out, d, U32.to_nat(pe)), d, base, pe}, Rr.gs_go(s), q2, Equal.sym(Rr.Gq, q2, Rr.gs_go(s), he)),
        h => h,
        Equal.trans(Bool, Dr.ok(out, Dr.drive(g, Dr.DQ{q2, [], base, acc}, z, Rr.out_lim())), Dr.ok(out, Dr.drive(g, Dr.DQ{Rr.gs_go_l(s, Rr.out_lim()), [], base, acc}, z, Rr.out_lim())), True{},
          Equal.cong(Rr.Gq, Bool, x => Dr.ok(out, Dr.drive(g, Dr.DQ{x, [], base, acc}, z, Rr.out_lim())), q2, Rr.gs_go_l(s, Rr.out_lim()), he), hok),
        hq2, hinv}

def STG.yield(s: Rr.Gs, +f: Nat, +acc: List<&2, Dr.Wv>, +base: U64.U64, +out: List<&2, U32>, -inp: Array<U32>, +d: Nat, +pe: U32, +z: List<&2, U32>, +n: U32, +hinv: {imp(Y7.all_ok(out, acc), inv(out, d, base, pe)) == True{} : Bool}, +hok: {Dr.ok(out, Dr.drive(f, Dr.DQ{Rr.GYield{s}, [], base, acc}, z, Rr.out_lim())) == True{} : Bool}) -> StG<Rr.GYield{s}, f, acc, base, out, inp, d, pe, z, n>:
  match f:
    case 0n:
      GDead{hok}
    case 1n+(+g):
      STG.y2(s, g, acc, base, out, inp, d, pe, z, n, hinv, hok, Y11.QGO(s, Rr.out_lim()))

def STG.f2(+Din: Nat, +hdi: {Nat.is_lt(Din, 32n) == True{} : Bool}, +h2i: {Nat.is_lt(2n+Din, 32n) == True{} : Bool}, +z: List<&2, U32>, +room: {Nat.is_lt(Pk.lenn(z), Lk.Bd(Din)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(z) : Nat}, +t: Arr.D.BT, +off: U64.U64, +st: U32, +kk: U32, -s: Rr.Gs, +g: Nat, +acc: List<&2, Dr.Wv>, +base: U64.U64, +out: List<&2, U32>, +d: Nat, +pe: U32, +hinv: {imp(Y7.all_ok(out, acc), inv(out, d, base, pe)) == True{} : Bool}, +hok: {Dr.ok(out, Dr.drive(g, Dr.DQ{Rr.gs_fed_l(Dr.put_bytes(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(off)), U32.to_nat(kk)), Arr.AR.toArr(t), st), st, kk, s, Rr.out_lim()), [], base, acc}, z, Rr.out_lim())) == True{} : Bool}, qb: Y11.QB<Rr.gs_fed_l(Dr.put_bytes(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(off)), U32.to_nat(kk)), Arr.AR.toArr(t), st), st, kk, s, Rr.out_lim())>) -> StG<Rr.GFill{Arr.AR.toArr(t), off, st, kk, s}, 1n+g, acc, base, out, Y2.AZ(Din, z), d, pe, z, n>:
  match qb:
    case Y11.QB{q2, +he, +hq2}:
      -fed = Rr.gs_fed(Dr.put_bytes(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(off)), U32.to_nat(kk)), Arr.AR.toArr(t), st), st, kk, s)
      GGo{q2, acc, base, d, pe,
        h => Equal.trans(Gz.Dvs, Gz.dv_step(Rr.GFill{Arr.AR.toArr(t), off, st, kk, s}, Y2.AZ(Din, z), Y10.A(out, d, U32.to_nat(pe)), d, base, pe, n), Gz.DvQ{fed, Y2.AZ(Din, z), Y10.A(out, d, U32.to_nat(pe)), d, base, pe}, Gz.DvQ{q2, Y2.AZ(Din, z), Y10.A(out, d, U32.to_nat(pe)), d, base, pe},
          Y3.FSTEP(Din, hdi, h2i, z, room, n, hn, t, off, st, kk, s, Y10.A(out, d, U32.to_nat(pe)), d, base, pe),
          Equal.cong(Rr.Gq, Gz.Dvs, x => Gz.DvQ{x, Y2.AZ(Din, z), Y10.A(out, d, U32.to_nat(pe)), d, base, pe}, fed, q2, Equal.sym(Rr.Gq, q2, fed, he))),
        h => h,
        Equal.trans(Bool, Dr.ok(out, Dr.drive(g, Dr.DQ{q2, [], base, acc}, z, Rr.out_lim())), Dr.ok(out, Dr.drive(g, Dr.DQ{fed, [], base, acc}, z, Rr.out_lim())), True{},
          Equal.cong(Rr.Gq, Bool, x => Dr.ok(out, Dr.drive(g, Dr.DQ{x, [], base, acc}, z, Rr.out_lim())), q2, fed, he), hok),
        hq2, hinv}

def STG.fill(+Din: Nat, +hdi: {Nat.is_lt(Din, 32n) == True{} : Bool}, +h2i: {Nat.is_lt(2n+Din, 32n) == True{} : Bool}, +z: List<&2, U32>, +room: {Nat.is_lt(Pk.lenn(z), Lk.Bd(Din)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(z) : Nat}, -w: Array<U32>, +off: U64.U64, +st: U32, +kk: U32, s: Rr.Gs, +f: Nat, +acc: List<&2, Dr.Wv>, +base: U64.U64, +out: List<&2, U32>, +d: Nat, +pe: U32, +hinv: {imp(Y7.all_ok(out, acc), inv(out, d, base, pe)) == True{} : Bool}, +hok: {Dr.ok(out, Dr.drive(f, Dr.DQ{Rr.GFill{w, off, st, kk, s}, [], base, acc}, z, Rr.out_lim())) == True{} : Bool}, sw: Sigma<&2, &2, Arr.D.BT, x => {Arr.AR.toArr(x) == w : Array<U32>}>) -> StG<Rr.GFill{w, off, st, kk, s}, f, acc, base, out, Y2.AZ(Din, z), d, pe, z, n>:
  match f:
    case 0n:
      GDead{hok}
    case 1n+(+g):
      match sw:
        case (+t, +h):
          +lw = List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(off)), U32.to_nat(kk))
          +hok2 = Equal.trans(Bool, Dr.ok(out, Dr.drive(g, Dr.DQ{Rr.gs_fed_l(Dr.put_bytes(lw, Arr.AR.toArr(t), st), st, kk, s, Rr.out_lim()), [], base, acc}, z, Rr.out_lim())), Dr.ok(out, Dr.drive(g, Dr.DQ{Rr.gs_fed_l(Dr.put_bytes(lw, w, st), st, kk, s, Rr.out_lim()), [], base, acc}, z, Rr.out_lim())), True{},
            Equal.cong(Array<U32>, Bool, x => Dr.ok(out, Dr.drive(g, Dr.DQ{Rr.gs_fed_l(Dr.put_bytes(lw, x, st), st, kk, s, Rr.out_lim()), [], base, acc}, z, Rr.out_lim())), Arr.AR.toArr(t), w, h), hok)
          %h : StG<Rr.GFill{_, off, st, kk, s}, 1n+g, acc, base, out, Y2.AZ(Din, z), d, pe, z, n>
          STG.f2(Din, hdi, h2i, z, room, n, hn, t, off, st, kk, s, g, acc, base, out, d, pe, hinv, hok2, Y11.QFED(Dr.put_bytes(lw, Arr.AR.toArr(t), st), st, kk, s, Rr.out_lim()))

# the invariant before a window, from all_ok after it
def IVW(+out: List<&2, U32>, +d: Nat, +base: U64.U64, +pe: U32, +w0: Dr.Wv, +acc: List<&2, Dr.Wv>, +hinv: {imp(Y7.all_ok(out, acc), inv(out, d, base, pe)) == True{} : Bool}, +h: {Y7.all_ok(out, w0 <> acc) == True{} : Bool}) -> Y13.Iv<out, d, base, pe>:
  INVX(out, d, base, pe, IMPE(Y7.all_ok(out, acc), inv(out, d, base, pe), hinv, Y7.ANDR(Dr.win_ok(out, w0), Y7.all_ok(out, acc), h)))

def W2V(+out: List<&2, U32>, +ok: {BL.large(out) == True{} : Bool}, +t: Arr.D.BT, +m: U32, -s: Rr.Gs, +acc: List<&2, Dr.Wv>, +base: U64.U64, -inp: Array<U32>, +d: Nat, +pe: U32, +n: U32, -q2: Rr.Gq, +he: {q2 == Rr.gs_next_l(Arr.AR.toArr(t), s, Y13.DR(m), Rr.out_lim()) : Rr.Gq}, +hinv: {imp(Y7.all_ok(out, acc), inv(out, d, base, pe)) == True{} : Bool}, +h: {Y7.all_ok(out, Dr.Wv{base, Y3.wbs(t, m)} <> acc) == True{} : Bool})
    -> {Gz.dv_step(Rr.GWin{Arr.AR.toArr(t), m, False{}, s}, inp, Y10.A(out, d, U32.to_nat(pe)), d, base, pe, n) == Gz.DvQ{q2, inp, Y10.A(out, Y13.DD(d, base, m), U32.to_nat(Y13.PE2(pe, base, m))), Y13.DD(d, base, m), U64.add_u32(base, Y13.DR(m)), Y13.PE2(pe, base, m)} : Gz.Dvs}:
  +w0 : Dr.Wv = Dr.Wv{base, Y3.wbs(t, m)}
  +base2 = U64.add_u32(base, Y13.DR(m))
  +D2 = Y13.DD(d, base, m)
  +pe2 = Y13.PE2(pe, base, m)
  -nx = Rr.gs_next(Arr.AR.toArr(t), s, Y13.DR(m))
  Equal.trans(Gz.Dvs, Gz.dv_step(Rr.GWin{Arr.AR.toArr(t), m, False{}, s}, inp, Y10.A(out, d, U32.to_nat(pe)), d, base, pe, n), Gz.DvQ{nx, inp, Y10.A(out, D2, U32.to_nat(pe2)), D2, base2, pe2}, Gz.DvQ{q2, inp, Y10.A(out, D2, U32.to_nat(pe2)), D2, base2, pe2},
    Y13.WG(out, ok, d, base, pe, t, m, Y7.ANDL(Dr.win_ok(out, w0), Y7.all_ok(out, acc), h), False{}, s, inp, IVW(out, d, base, pe, w0, acc, hinv, h)),
    Equal.cong(Rr.Gq, Gz.Dvs, x => Gz.DvQ{x, inp, Y10.A(out, D2, U32.to_nat(pe2)), D2, base2, pe2}, nx, q2, Equal.sym(Rr.Gq, q2, nx, he)))

def W2I(+out: List<&2, U32>, +ok: {BL.large(out) == True{} : Bool}, +t: Arr.D.BT, +m: U32, +acc: List<&2, Dr.Wv>, +base: U64.U64, +d: Nat, +pe: U32, +hinv: {imp(Y7.all_ok(out, acc), inv(out, d, base, pe)) == True{} : Bool}, +h: {Y7.all_ok(out, Dr.Wv{base, Y3.wbs(t, m)} <> acc) == True{} : Bool}) -> {inv(out, Y13.DD(d, base, m), U64.add_u32(base, Y13.DR(m)), Y13.PE2(pe, base, m)) == True{} : Bool}:
  +w0 : Dr.Wv = Dr.Wv{base, Y3.wbs(t, m)}
  INVB(out, Y13.DD(d, base, m), U64.add_u32(base, Y13.DR(m)), Y13.PE2(pe, base, m), Y13.WN(out, ok, d, base, pe, t, m, Y7.ANDL(Dr.win_ok(out, w0), Y7.all_ok(out, acc), h), IVW(out, d, base, pe, w0, acc, hinv, h)))

def W2B(+out: List<&2, U32>, +w0: Dr.Wv, +acc: List<&2, Dr.Wv>, +h: {Y7.all_ok(out, w0 <> acc) == True{} : Bool}) -> {Y7.all_ok(out, acc) == True{} : Bool}:
  Y7.ANDR(Dr.win_ok(out, w0), Y7.all_ok(out, acc), h)

def STG.w2(+out: List<&2, U32>, +ok: {BL.large(out) == True{} : Bool}, +t: Arr.D.BT, +m: U32, -s: Rr.Gs, +g: Nat, +acc: List<&2, Dr.Wv>, +base: U64.U64, -inp: Array<U32>, +d: Nat, +pe: U32, +z: List<&2, U32>, +n: U32, +hinv: {imp(Y7.all_ok(out, acc), inv(out, d, base, pe)) == True{} : Bool}, +hok: {Dr.ok(out, Dr.drive(g, Dr.DQ{Rr.gs_next_l(Arr.AR.toArr(t), s, Y13.DR(m), Rr.out_lim()), [], U64.add_u32(base, Y13.DR(m)), Dr.Wv{base, Y3.wbs(t, m)} <> acc}, z, Rr.out_lim())) == True{} : Bool}, qb: Y11.QB<Rr.gs_next_l(Arr.AR.toArr(t), s, Y13.DR(m), Rr.out_lim())>) -> StG<Rr.GWin{Arr.AR.toArr(t), m, False{}, s}, 1n+g, acc, base, out, inp, d, pe, z, n>:
  match qb:
    case Y11.QB{q2, +he, +hq2}:
      +w0 : Dr.Wv = Dr.Wv{base, Y3.wbs(t, m)}
      +acc2 : List<&2, Dr.Wv> = w0 <> acc
      +base2 = U64.add_u32(base, Y13.DR(m))
      +D2 = Y13.DD(d, base, m)
      +pe2 = Y13.PE2(pe, base, m)
      -nx = Rr.gs_next(Arr.AR.toArr(t), s, Y13.DR(m))
      GGo{q2, acc2, base2, D2, pe2,
        h => W2V(out, ok, t, m, s, acc, base, inp, d, pe, n, q2, he, hinv, h),
        h => W2B(out, w0, acc, h),
        Equal.trans(Bool, Dr.ok(out, Dr.drive(g, Dr.DQ{q2, [], base2, acc2}, z, Rr.out_lim())), Dr.ok(out, Dr.drive(g, Dr.DQ{nx, [], base2, acc2}, z, Rr.out_lim())), True{},
          Equal.cong(Rr.Gq, Bool, x => Dr.ok(out, Dr.drive(g, Dr.DQ{x, [], base2, acc2}, z, Rr.out_lim())), q2, nx, he), hok),
        hq2,
        IMPF(Y7.all_ok(out, acc2), inv(out, D2, base2, pe2), h => W2I(out, ok, t, m, acc, base, d, pe, hinv, h))}

# the drive's window step, with w as a tree
def HOKW(+out: List<&2, U32>, +g: Nat, +t: Arr.D.BT, -w: Array<U32>, +h: {Arr.AR.toArr(t) == w : Array<U32>}, +m: U32, eof: Bool, -s: Rr.Gs, +base: U64.U64, +acc: List<&2, Dr.Wv>, +z: List<&2, U32>, +hok: {Dr.ok(out, Dr.drive(g, Dr.dw_win(Dr.get_bytes(U32.to_nat(m), Dr.Gb{w, []}, 0), m, eof, s, [], base, acc, Rr.out_lim()), z, Rr.out_lim())) == True{} : Bool}) -> {Dr.ok(out, Dr.drive(g, Dr.dw_win(Dr.Gb{Arr.AR.toArr(t), Y0.gbacc(Dr.get_bytes(U32.to_nat(m), Dr.Gb{Arr.AR.toArr(t), []}, 0))}, m, eof, s, [], base, acc, Rr.out_lim()), z, Rr.out_lim())) == True{} : Bool}:
  Equal.trans(Bool, Dr.ok(out, Dr.drive(g, Dr.dw_win(Dr.Gb{Arr.AR.toArr(t), Y0.gbacc(Dr.get_bytes(U32.to_nat(m), Dr.Gb{Arr.AR.toArr(t), []}, 0))}, m, eof, s, [], base, acc, Rr.out_lim()), z, Rr.out_lim())), Dr.ok(out, Dr.drive(g, Dr.dw_win(Dr.get_bytes(U32.to_nat(m), Dr.Gb{Arr.AR.toArr(t), []}, 0), m, eof, s, [], base, acc, Rr.out_lim()), z, Rr.out_lim())), True{},
    Equal.cong(Dr.Ds, Bool, y => Dr.ok(out, Dr.drive(g, y, z, Rr.out_lim())), Dr.dw_win(Dr.Gb{Arr.AR.toArr(t), Y0.gbacc(Dr.get_bytes(U32.to_nat(m), Dr.Gb{Arr.AR.toArr(t), []}, 0))}, m, eof, s, [], base, acc, Rr.out_lim()), Dr.dw_win(Dr.get_bytes(U32.to_nat(m), Dr.Gb{Arr.AR.toArr(t), []}, 0), m, eof, s, [], base, acc, Rr.out_lim()), Equal.sym(Dr.Ds, Dr.dw_win(Dr.get_bytes(U32.to_nat(m), Dr.Gb{Arr.AR.toArr(t), []}, 0), m, eof, s, [], base, acc, Rr.out_lim()), Dr.dw_win(Dr.Gb{Arr.AR.toArr(t), Y0.gbacc(Dr.get_bytes(U32.to_nat(m), Dr.Gb{Arr.AR.toArr(t), []}, 0))}, m, eof, s, [], base, acc, Rr.out_lim()), Y3.DWT(t, m, eof, s, base, acc, Rr.out_lim()))),
    Equal.trans(Bool, Dr.ok(out, Dr.drive(g, Dr.dw_win(Dr.get_bytes(U32.to_nat(m), Dr.Gb{Arr.AR.toArr(t), []}, 0), m, eof, s, [], base, acc, Rr.out_lim()), z, Rr.out_lim())), Dr.ok(out, Dr.drive(g, Dr.dw_win(Dr.get_bytes(U32.to_nat(m), Dr.Gb{w, []}, 0), m, eof, s, [], base, acc, Rr.out_lim()), z, Rr.out_lim())), True{},
      Equal.cong(Array<U32>, Bool, x => Dr.ok(out, Dr.drive(g, Dr.dw_win(Dr.get_bytes(U32.to_nat(m), Dr.Gb{x, []}, 0), m, eof, s, [], base, acc, Rr.out_lim()), z, Rr.out_lim())), Arr.AR.toArr(t), w, h),
      hok))

def STG.win(eof: Bool, -w: Array<U32>, +m: U32, s: Rr.Gs, +out: List<&2, U32>, +ok: {BL.large(out) == True{} : Bool}, +f: Nat, +acc: List<&2, Dr.Wv>, +base: U64.U64, -inp: Array<U32>, +d: Nat, +pe: U32, +z: List<&2, U32>, +n: U32, +hinv: {imp(Y7.all_ok(out, acc), inv(out, d, base, pe)) == True{} : Bool}, +hok: {Dr.ok(out, Dr.drive(f, Dr.DQ{Rr.GWin{w, m, eof, s}, [], base, acc}, z, Rr.out_lim())) == True{} : Bool}, sw: Sigma<&2, &2, Arr.D.BT, x => {Arr.AR.toArr(x) == w : Array<U32>}>) -> StG<Rr.GWin{w, m, eof, s}, f, acc, base, out, inp, d, pe, z, n>:
  match eof:
    case True{}:
      match f:
        case 0n:
          GDead{hok}
        case 1n+(+g):
          match sw:
            case (+t, +h):
              +hokt = HOKW(out, g, t, w, h, m, True{}, s, base, acc, z, hok)
              %h : StG<Rr.GWin{_, m, True{}, s}, 1n+g, acc, base, out, inp, d, pe, z, n>
              +w0 : Dr.Wv = Dr.Wv{base, Y3.wbs(t, m)}
              +hW = okD(out, g, w0 <> acc, Rr.RDone{}, z, hokt)
              +hall = Y7.ENDOK(w0 <> acc, Rr.RDone{}, out, hW)
              +hw = Y7.ANDL(Dr.win_ok(out, w0), Y7.all_ok(out, acc), hall)
              +ha = Y7.ANDR(Dr.win_ok(out, w0), Y7.all_ok(out, acc), hall)
              +iv = INVX(out, d, base, pe, IMPE(Y7.all_ok(out, acc), inv(out, d, base, pe), hinv, ha))
              +hl = Y7.DOKL(base, Y3.wbs(t, m), acc, out, hW)
              GEnd{ha, Equal.trans(Gz.Dvs, Gz.dv_step(Rr.GWin{Arr.AR.toArr(t), m, True{}, s}, inp, Y10.A(out, d, U32.to_nat(pe)), d, base, pe, n), Gz.DvEnd{Gz.GzOk{Y10.A(out, Y13.DD(d, base, m), U32.to_nat(Y13.PE2(pe, base, m))), Y13.wE(base, m)}}, Gz.DvEnd{Y13.GOAL(out)},
                Y13.WG(out, ok, d, base, pe, t, m, hw, True{}, s, inp, iv),
                Equal.cong(Gz.Gv, Gz.Dvs, v => Gz.DvEnd{v}, Gz.GzOk{Y10.A(out, Y13.DD(d, base, m), U32.to_nat(Y13.PE2(pe, base, m))), Y13.wE(base, m)}, Y13.GOAL(out), Y13.WEND(out, ok, d, base, pe, t, m, hw, hl, iv)))}
    case False{}:
      match f:
        case 0n:
          GDead{hok}
        case 1n+(+g):
          match sw:
            case (+t, +h):
              +hokt = HOKW(out, g, t, w, h, m, False{}, s, base, acc, z, hok)
              %h : StG<Rr.GWin{_, m, False{}, s}, 1n+g, acc, base, out, inp, d, pe, z, n>
              STG.w2(out, ok, t, m, s, g, acc, base, inp, d, pe, z, n, hinv, hokt, Y11.QNEXT(Arr.AR.toArr(t), s, Y13.DR(m), Rr.out_lim()))

def STEPG(q: Rr.Gq, +f: Nat, +acc: List<&2, Dr.Wv>, +base: U64.U64, +out: List<&2, U32>, +ok: {BL.large(out) == True{} : Bool}, +Din: Nat, +hdi: {Nat.is_lt(Din, 32n) == True{} : Bool}, +h2i: {Nat.is_lt(2n+Din, 32n) == True{} : Bool}, +z: List<&2, U32>, +room: {Nat.is_lt(Pk.lenn(z), Lk.Bd(Din)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(z) : Nat}, +d: Nat, +pe: U32, +hq: {Y11.qok(q) == True{} : Bool}, +hinv: {imp(Y7.all_ok(out, acc), inv(out, d, base, pe)) == True{} : Bool}, +hok: {Dr.ok(out, Dr.drive(f, Dr.DQ{q, [], base, acc}, z, Rr.out_lim())) == True{} : Bool}) -> StG<q, f, acc, base, out, Y2.AZ(Din, z), d, pe, z, n>:
  match q:
    case Rr.GBad{st}:
      STG.bad(st, f, acc, base, out, Y2.AZ(Din, z), d, pe, z, n, hq, hok)
    case Rr.GYield{s}:
      STG.yield(s, f, acc, base, out, Y2.AZ(Din, z), d, pe, z, n, hinv, hok)
    case Rr.GFill{w, +off, +st, +kk, s}:
      STG.fill(Din, hdi, h2i, z, room, n, hn, w, off, st, kk, s, f, acc, base, out, d, pe, hinv, hok, Gg.TOFS(w))
    case Rr.GWin{w, +m, eof, s}:
      STG.win(eof, w, m, s, out, ok, f, acc, base, Y2.AZ(Din, z), d, pe, z, n, hinv, hok, Gg.TOFS(w))

# Exported: run side by side from q, an ok drive and the invariant (under
# all_ok) make decode_verified's run end with out
def SG(+f: Nat, -q: Rr.Gq, +acc: List<&2, Dr.Wv>, +base: U64.U64, +out: List<&2, U32>, +ok: {BL.large(out) == True{} : Bool}, +Din: Nat, +hdi: {Nat.is_lt(Din, 32n) == True{} : Bool}, +h2i: {Nat.is_lt(2n+Din, 32n) == True{} : Bool}, +z: List<&2, U32>, +room: {Nat.is_lt(Pk.lenn(z), Lk.Bd(Din)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(z) : Nat}, +d: Nat, +pe: U32, +hq: {Y11.qok(q) == True{} : Bool}, +hinv: {imp(Y7.all_ok(out, acc), inv(out, d, base, pe)) == True{} : Bool}, +hok: {Dr.ok(out, Dr.drive(f, Dr.DQ{q, [], base, acc}, z, Rr.out_lim())) == True{} : Bool}, w: StG<q, f, acc, base, out, Y2.AZ(Din, z), d, pe, z, n>) -> Sr<f, q, acc, base, out, Y2.AZ(Din, z), d, pe, n>:
  match f:
    case 0n:
      Nt.clash.ft(Sr<0n, q, acc, base, out, Y2.AZ(Din, z), d, pe, n>, hok)
    case 1n+(+g):
      match w:
        case GDead{+h}:
          Nt.clash.ft(Sr<1n+g, q, acc, base, out, Y2.AZ(Din, z), d, pe, n>, h)
        case GEnd{+ha, +hv}:
          -inp = Y2.AZ(Din, z)
          -A0 = Y10.A(out, d, U32.to_nat(pe))
          Sr{ha, Equal.trans(Gz.Gv, Gz.dv_go(g, Gz.dv_step(q, inp, A0, d, base, pe, n), n), Gz.dv_go(g, Gz.DvEnd{Y13.GOAL(out)}, n), Y13.GOAL(out),
            Equal.cong(Gz.Dvs, Gz.Gv, x => Gz.dv_go(g, x, n), Gz.dv_step(q, inp, A0, d, base, pe, n), Gz.DvEnd{Y13.GOAL(out)}, hv),
            Y3.DGE(g, Y13.GOAL(out), n))}
        case GGo{q2, +acc2, +base2, +d2, +pe2, hv, hb, +hok2, +hq2, +hinv2}:
          -inp = Y2.AZ(Din, z)
          -A0 = Y10.A(out, d, U32.to_nat(pe))
          +r = SG(g, q2, acc2, base2, out, ok, Din, hdi, h2i, z, room, n, hn, d2, pe2, hq2, hinv2, hok2, STEPG(q2, g, acc2, base2, out, ok, Din, hdi, h2i, z, room, n, hn, d2, pe2, hq2, hinv2, hok2))
          +ha2 = Sr.a(g, q2, acc2, base2, out, inp, d2, pe2, n, r)
          Sr{hb(ha2), Equal.trans(Gz.Gv, Gz.dv_go(g, Gz.dv_step(q, inp, A0, d, base, pe, n), n), Gz.dv_go(g, Gz.DvQ{q2, inp, Y10.A(out, d2, U32.to_nat(pe2)), d2, base2, pe2}, n), Y13.GOAL(out),
            Equal.cong(Gz.Dvs, Gz.Gv, x => Gz.dv_go(g, x, n), Gz.dv_step(q, inp, A0, d, base, pe, n), Gz.DvQ{q2, inp, Y10.A(out, d2, U32.to_nat(pe2)), d2, base2, pe2}, hv(ha2)),
            Sr.e(g, q2, acc2, base2, out, inp, d2, pe2, n, r))}
