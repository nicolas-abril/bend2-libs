# decode_verified's run (gzip.bend's dv_go) against drive.bend's drive of
# the same file with no drop requests: request for request the same, the
# fills answered alike (gy1 CPY, gy2 FILLQ), each window handed back as
# the drive hands it back. SB: when the drive stops at damage (Dr.bad),
# decode_verified does not pass (a window past 2^30 bytes of output stops
# it earlier, GzBadData, which does not pass either).
import Base
import ../gzip.bend as Gz
import ../reader.bend as Rr
import ../drive.bend as Dr
import ../../u64/u64.bend as U64
import ../../byte-words/words.bend as Words
import ./gy0.bend as Y0
import ./gy1.bend as Y1
import ./gy2.bend as Y2
import ../../proof-kit/gget.bend as Gg
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/nat.bend as Nt

# get_bytes keeps the array (gx4's GBT)
def GBT(+k: Nat, +t: Arr.D.BT, +acc: List<&2, U32>, +j: U32) -> {Dr.get_bytes(k, Dr.Gb{Arr.AR.toArr(t), acc}, j) == Dr.Gb{Arr.AR.toArr(t), Y0.gbacc(Dr.get_bytes(k, Dr.Gb{Arr.AR.toArr(t), acc}, j))} : Dr.Gb}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +e0 = Equal.cong(Array<U32> & U32, Array<U32> & U32, r => Words.wb_of(r, ((j .&. 3) << 3n : U32)), Array.get(U32, Arr.AR.toArr(t), (j >> 2n : U32)), (Arr.AR.toArr(t), Arr.D.bt.get(t, (j >> 2n : U32))), Gg.gget(t, (j >> 2n : U32)))
      +e1 = Equal.cong(Array<U32> & U32, Dr.Gb, r => Dr.get_bytes(p, Dr.gb_cons(r, acc), (j + 1 : U32)), Words.byte_at(Arr.AR.toArr(t), j), Words.wb_of((Arr.AR.toArr(t), Arr.D.bt.get(t, (j >> 2n : U32))), ((j .&. 3) << 3n : U32)), e0)
      +ih = GBT(p, t, Y0.gbacc(Dr.gb_cons(Words.wb_of((Arr.AR.toArr(t), Arr.D.bt.get(t, (j >> 2n : U32))), ((j .&. 3) << 3n : U32)), acc)), (j + 1 : U32))
      Equal.trans(Dr.Gb, Dr.get_bytes(1n+p, Dr.Gb{Arr.AR.toArr(t), acc}, j), Dr.get_bytes(p, Dr.gb_cons(Words.wb_of((Arr.AR.toArr(t), Arr.D.bt.get(t, (j >> 2n : U32))), ((j .&. 3) << 3n : U32)), acc), (j + 1 : U32)), Dr.Gb{Arr.AR.toArr(t), Y0.gbacc(Dr.get_bytes(1n+p, Dr.Gb{Arr.AR.toArr(t), acc}, j))}, e1, Equal.trans(Dr.Gb, Dr.get_bytes(p, Dr.gb_cons(Words.wb_of((Arr.AR.toArr(t), Arr.D.bt.get(t, (j >> 2n : U32))), ((j .&. 3) << 3n : U32)), acc), (j + 1 : U32)), Dr.Gb{Arr.AR.toArr(t), Y0.gbacc(Dr.get_bytes(p, Dr.gb_cons(Words.wb_of((Arr.AR.toArr(t), Arr.D.bt.get(t, (j >> 2n : U32))), ((j .&. 3) << 3n : U32)), acc), (j + 1 : U32)))}, Dr.Gb{Arr.AR.toArr(t), Y0.gbacc(Dr.get_bytes(1n+p, Dr.Gb{Arr.AR.toArr(t), acc}, j))}, ih, Equal.cong(Dr.Gb, Dr.Gb, w => Dr.Gb{Arr.AR.toArr(t), Y0.gbacc(w)}, Dr.get_bytes(p, Dr.gb_cons(Words.wb_of((Arr.AR.toArr(t), Arr.D.bt.get(t, (j >> 2n : U32))), ((j .&. 3) << 3n : U32)), acc), (j + 1 : U32)), Dr.get_bytes(1n+p, Dr.Gb{Arr.AR.toArr(t), acc}, j), Equal.sym(Dr.Gb, Dr.get_bytes(1n+p, Dr.Gb{Arr.AR.toArr(t), acc}, j), Dr.get_bytes(p, Dr.gb_cons(Words.wb_of((Arr.AR.toArr(t), Arr.D.bt.get(t, (j >> 2n : U32))), ((j .&. 3) << 3n : U32)), acc), (j + 1 : U32)), e1))))

# ... for any array
def GBA.s(+k: Nat, -a: Array<U32>, +acc: List<&2, U32>, +j: U32, s: Sigma<&2, &2, Arr.D.BT, t => {Arr.AR.toArr(t) == a : Array<U32>}>) -> {Dr.get_bytes(k, Dr.Gb{a, acc}, j) == Dr.Gb{a, Y0.gbacc(Dr.get_bytes(k, Dr.Gb{a, acc}, j))} : Dr.Gb}:
  match s:
    case (+t, +h):
      %h : {Dr.get_bytes(k, Dr.Gb{_, acc}, j) == Dr.Gb{_, Y0.gbacc(Dr.get_bytes(k, Dr.Gb{_, acc}, j))} : Dr.Gb}
      GBT(k, t, acc, j)

def GBA(+k: Nat, a: Array<U32>, +acc: List<&2, U32>, +j: U32) -> {Dr.get_bytes(k, Dr.Gb{a, acc}, j) == Dr.Gb{a, Y0.gbacc(Dr.get_bytes(k, Dr.Gb{a, acc}, j))} : Dr.Gb}:
  GBA.s(k, a, acc, j, Gg.TOFS(a))

# copy, for any arrays (gy1's CPY)
def CPA.s(-s: Array<U32>, -t: Array<U32>, +i: U32, +j: U32, +k: U32, hs: Sigma<&2, &2, Arr.D.BT, x => {Arr.AR.toArr(x) == s : Array<U32>}>, ht: Sigma<&2, &2, Arr.D.BT, x => {Arr.AR.toArr(x) == t : Array<U32>}>) -> {Gz.copy(Gz.Cp{s, t}, i, j, k) == Gz.Cp{s, Dr.put_bytes(Y0.gbl(Dr.get_bytes(U32.to_nat(k), Dr.Gb{s, []}, i)), t, j)} : Gz.Cp}:
  match hs:
    case (+S, +eS):
      match ht:
        case (+T, +eT):
          %eS : {Gz.copy(Gz.Cp{_, t}, i, j, k) == Gz.Cp{_, Dr.put_bytes(Y0.gbl(Dr.get_bytes(U32.to_nat(k), Dr.Gb{_, []}, i)), t, j)} : Gz.Cp}
          %eT : {Gz.copy(Gz.Cp{Arr.AR.toArr(S), _}, i, j, k) == Gz.Cp{Arr.AR.toArr(S), Dr.put_bytes(Y0.gbl(Dr.get_bytes(U32.to_nat(k), Dr.Gb{Arr.AR.toArr(S), []}, i)), _, j)} : Gz.Cp}
          Y1.CPY(S, T, i, j, k)

def CPA(s: Array<U32>, t: Array<U32>, +i: U32, +j: U32, +k: U32) -> {Gz.copy(Gz.Cp{s, t}, i, j, k) == Gz.Cp{s, Dr.put_bytes(Y0.gbl(Dr.get_bytes(U32.to_nat(k), Dr.Gb{s, []}, i)), t, j)} : Gz.Cp}:
  CPA.s(s, t, i, j, k, Gg.TOFS(s), Gg.TOFS(t))

# a finished run's result, whatever the fuel
def DGE(+f: Nat, -v: Gz.Gv, +n: U32) -> {Gz.dv_go(f, Gz.DvEnd{v}, n) == v : Gz.Gv}:
  match f:
    case 0n:
      {==}
    case 1n+(+g):
      {==}

def DRE(+f: Nat, +x: List<&2, Dr.Wv>, -st: Rr.Rs, +z: List<&2, U32>, +lim: U32) -> {Dr.drive(f, Dr.DEnd{x, st}, z, lim) == Dr.Dv{List.reverse(&2, Dr.Wv, x), st} : Dr.Dv}:
  match f:
    case 0n:
      {==}
    case 1n+(+g):
      {==}

# the output array after dv_grow, as a tree
type Ogw<-g: Gz.Og> is Type:
  Ogw{a: Arr.D.BT, d: Nat, h: {g == Gz.Og{Arr.AR.toArr(a), d} : Gz.Og}}

def OGS(-A: Array<U32>, +D: Nat, +s: Sigma<&2, &2, Arr.D.BT, x => {Arr.AR.toArr(x) == A : Array<U32>}>) -> Ogw<Gz.Og{A, D}>:
  match s:
    case (+x, +hx):
      Ogw{x, D, Equal.cong(Array<U32>, Gz.Og, y => Gz.Og{y, D}, A, Arr.AR.toArr(x), Equal.sym(Array<U32>, Arr.AR.toArr(x), A, hx))}

def OGW(less: Bool, +T: Arr.D.BT, +d: Nat, +d2: Nat, +pe: U32) -> Ogw<Gz.dv_grow(less, Arr.AR.toArr(T), d, d2, pe)>:
  match less:
    case True{}:
      OGS(Gz.cp_dst(Gz.copy(Gz.Cp{Arr.AR.toArr(T), Array.new(U32, d2, 0)}, 0, 0, pe)), d2, Gg.TOFS(Gz.cp_dst(Gz.copy(Gz.Cp{Arr.AR.toArr(T), Array.new(U32, d2, 0)}, 0, 0, pe))))
    case False{}:
      Ogw{T, d, {==}}

# a window that is not the last: refused (past 2^30 bytes), or copied out
# and handed back
type Wr<-v: Gz.Dvs, -q: Rr.Gq, -b: U64.U64, -inp: Array<U32>> is Type:
  WBad{h: {v == Gz.DvEnd{Gz.GzBadData{}} : Gz.Dvs}}
  WGo{t: Arr.D.BT, d: Nat, p: U32, h: {v == Gz.DvQ{q, inp, Arr.AR.toArr(t), d, b, p} : Gz.Dvs}}

def WGO(-v: Gz.Dvs, -q: Rr.Gq, -b: U64.U64, -inp: Array<U32>, -o: Array<U32>, +D: Nat, +p: U32, +h: {v == Gz.DvQ{q, inp, o, D, b, p} : Gz.Dvs}, +s: Sigma<&2, &2, Arr.D.BT, x => {Arr.AR.toArr(x) == o : Array<U32>}>) -> Wr<v, q, b, inp>:
  match s:
    case (+x, +hx):
      WGo{x, D, p, Equal.trans(Gz.Dvs, v, Gz.DvQ{q, inp, o, D, b, p}, Gz.DvQ{q, inp, Arr.AR.toArr(x), D, b, p}, h, Equal.cong(Array<U32>, Gz.Dvs, a => Gz.DvQ{q, inp, a, D, b, p}, o, Arr.AR.toArr(x), Equal.sym(Array<U32>, Arr.AR.toArr(x), o, hx)))}

def WST2(+tw: Arr.D.BT, +m: U32, -s: Rr.Gs, -inp: Array<U32>, +T: Arr.D.BT, +d: Nat, +base: U64.U64, +pe: U32, og: Ogw<Gz.dv_grow(Nat.is_lt(d, Words.depth_for((((U64.low(base) + m : U32) >> 2n) + 3 : U32))), Arr.AR.toArr(T), d, Words.depth_for((((U64.low(base) + m : U32) >> 2n) + 3 : U32)), pe)>) -> Wr<Gz.dv_win(True{}, Arr.AR.toArr(tw), m, False{}, s, inp, Arr.AR.toArr(T), d, base, pe), Rr.gs_next(Arr.AR.toArr(tw), s, Rr.drop_for(m, 4294967295)), U64.add_u32(base, Rr.drop_for(m, 4294967295)), inp>:
  match og:
    case Ogw{+A, +D, +hA}:
      +b = U64.low(base)
      +e = (b + m : U32)
      +d2 = Words.depth_for(((e >> 2n) + 3 : U32))
      +k = Gz.pick(U32.is_le(pe, e), (e - pe : U32), 0)
      +dr = Rr.drop_for(m, 4294967295)
      +hcp = Y1.CPY(tw, A, (pe - b : U32), pe, k)
      WGO(Gz.dv_win(True{}, Arr.AR.toArr(tw), m, False{}, s, inp, Arr.AR.toArr(T), d, base, pe), Rr.gs_next(Arr.AR.toArr(tw), s, dr), U64.add_u32(base, dr), inp, Dr.put_bytes(Y0.gbl(Dr.get_bytes(U32.to_nat(k), Dr.Gb{Arr.AR.toArr(tw), []}, (pe - b : U32))), Arr.AR.toArr(A), pe), D, (pe + k : U32),
        Equal.trans(Gz.Dvs, Gz.dv_put(Gz.dv_grow(Nat.is_lt(d, d2), Arr.AR.toArr(T), d, d2, pe), Arr.AR.toArr(tw), m, False{}, s, inp, base, b, e, pe), Gz.dv_put(Gz.Og{Arr.AR.toArr(A), D}, Arr.AR.toArr(tw), m, False{}, s, inp, base, b, e, pe), Gz.DvQ{Rr.gs_next(Arr.AR.toArr(tw), s, dr), inp, Dr.put_bytes(Y0.gbl(Dr.get_bytes(U32.to_nat(k), Dr.Gb{Arr.AR.toArr(tw), []}, (pe - b : U32))), Arr.AR.toArr(A), pe), D, U64.add_u32(base, dr), (pe + k : U32)},
          Equal.cong(Gz.Og, Gz.Dvs, g => Gz.dv_put(g, Arr.AR.toArr(tw), m, False{}, s, inp, base, b, e, pe), Gz.dv_grow(Nat.is_lt(d, d2), Arr.AR.toArr(T), d, d2, pe), Gz.Og{Arr.AR.toArr(A), D}, hA),
          Equal.cong(Gz.Cp, Gz.Dvs, c => Gz.dv_next(False{}, c, s, inp, D, base, m, e, (pe + k : U32)), Gz.copy(Gz.Cp{Arr.AR.toArr(tw), Arr.AR.toArr(A)}, (pe - b : U32), pe, k), Gz.Cp{Arr.AR.toArr(tw), Dr.put_bytes(Y0.gbl(Dr.get_bytes(U32.to_nat(k), Dr.Gb{Arr.AR.toArr(tw), []}, (pe - b : U32))), Arr.AR.toArr(A), pe)}, hcp)),
        Gg.TOFS(Dr.put_bytes(Y0.gbl(Dr.get_bytes(U32.to_nat(k), Dr.Gb{Arr.AR.toArr(tw), []}, (pe - b : U32))), Arr.AR.toArr(A), pe)))

def WSTEP(c: Bool, +tw: Arr.D.BT, +m: U32, -s: Rr.Gs, -inp: Array<U32>, +T: Arr.D.BT, +d: Nat, +base: U64.U64, +pe: U32) -> Wr<Gz.dv_win(c, Arr.AR.toArr(tw), m, False{}, s, inp, Arr.AR.toArr(T), d, base, pe), Rr.gs_next(Arr.AR.toArr(tw), s, Rr.drop_for(m, 4294967295)), U64.add_u32(base, Rr.drop_for(m, 4294967295)), inp>:
  match c:
    case False{}:
      WBad{{==}}
    case True{}:
      WST2(tw, m, s, inp, T, d, base, pe, OGW(Nat.is_lt(d, Words.depth_for((((U64.low(base) + m : U32) >> 2n) + 3 : U32))), T, d, Words.depth_for((((U64.low(base) + m : U32) >> 2n) + 3 : U32)), pe))

# a fill answered as the drive answers it (gy1 CPY, gy2 FILLQ)
def FSTEP(+Din: Nat, +hd: {Nat.is_lt(Din, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+Din, 32n) == True{} : Bool}, +z: List<&2, U32>, +room: {Nat.is_lt(Pk.lenn(z), Lk.Bd(Din)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(z) : Nat}, +tw: Arr.D.BT, +off: U64.U64, +st: U32, +kk: U32, -s: Rr.Gs, -out: Array<U32>, +d: Nat, +base: U64.U64, +pe: U32) -> {Gz.dv_step(Rr.GFill{Arr.AR.toArr(tw), off, st, kk, s}, Y2.AZ(Din, z), out, d, base, pe, n) == Gz.DvQ{Rr.gs_fed(Dr.put_bytes(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(off)), U32.to_nat(kk)), Arr.AR.toArr(tw), st), st, kk, s), Y2.AZ(Din, z), out, d, base, pe} : Gz.Dvs}:
  +K = U64.clamp(U64.sub_sat(U64.from_u32(n), off), kk)
  -PG = Dr.put_bytes(Y0.gbl(Dr.get_bytes(U32.to_nat(K), Dr.Gb{Y2.AZ(Din, z), []}, U64.low(off))), Arr.AR.toArr(tw), st)
  -PT = Dr.put_bytes(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(off)), U32.to_nat(kk)), Arr.AR.toArr(tw), st)
  Equal.trans(Gz.Dvs, Gz.dv_fed(Gz.copy(Gz.Cp{Y2.AZ(Din, z), Arr.AR.toArr(tw)}, U64.low(off), st, K), s, st, kk, out, d, base, pe), Gz.dv_fed(Gz.Cp{Y2.AZ(Din, z), PG}, s, st, kk, out, d, base, pe), Gz.DvQ{Rr.gs_fed(PT, st, kk, s), Y2.AZ(Din, z), out, d, base, pe},
    Equal.cong(Gz.Cp, Gz.Dvs, c => Gz.dv_fed(c, s, st, kk, out, d, base, pe), Gz.copy(Gz.Cp{Y2.AZ(Din, z), Arr.AR.toArr(tw)}, U64.low(off), st, K), Gz.Cp{Y2.AZ(Din, z), PG}, Y1.CPY(Pk.packr(Din, Lk.rev_onto(z, [])), tw, U64.low(off), st, K)),
    Equal.cong(Array<U32>, Gz.Dvs, a => Gz.DvQ{Rr.gs_fed(a, st, kk, s), Y2.AZ(Din, z), out, d, base, pe}, PG, PT, Y2.FILLQ(Din, hd, h2, z, room, n, hn, off, kk, Arr.AR.toArr(tw), st)))

# damage seen by the drive is not passed: dv_bad of any state
def PB(+g: Nat, st: Rr.Rs, +n: U32) -> {Gz.passed(Gz.dv_go(g, Gz.dv_bad(st), n)) == False{} : Bool}:
  match st:
    case Rr.RBadCrc{}:
      Equal.cong(Gz.Gv, Bool, v => Gz.passed(v), Gz.dv_go(g, Gz.DvEnd{Gz.GzBadCrc{}}, n), Gz.GzBadCrc{}, DGE(g, Gz.GzBadCrc{}, n))
    case Rr.RBadSize{}:
      Equal.cong(Gz.Gv, Bool, v => Gz.passed(v), Gz.dv_go(g, Gz.DvEnd{Gz.GzBadSize{}}, n), Gz.GzBadSize{}, DGE(g, Gz.GzBadSize{}, n))
    case Rr.RGo{}:
      Equal.cong(Gz.Gv, Bool, v => Gz.passed(v), Gz.dv_go(g, Gz.DvEnd{Gz.GzBadData{}}, n), Gz.GzBadData{}, DGE(g, Gz.GzBadData{}, n))
    case Rr.RFull{}:
      Equal.cong(Gz.Gv, Bool, v => Gz.passed(v), Gz.dv_go(g, Gz.DvEnd{Gz.GzBadData{}}, n), Gz.GzBadData{}, DGE(g, Gz.GzBadData{}, n))
    case Rr.RIn{}:
      Equal.cong(Gz.Gv, Bool, v => Gz.passed(v), Gz.dv_go(g, Gz.DvEnd{Gz.GzBadData{}}, n), Gz.GzBadData{}, DGE(g, Gz.GzBadData{}, n))
    case Rr.RDone{}:
      Equal.cong(Gz.Gv, Bool, v => Gz.passed(v), Gz.dv_go(g, Gz.DvEnd{Gz.GzBadData{}}, n), Gz.GzBadData{}, DGE(g, Gz.GzBadData{}, n))
    case Rr.RBadData{}:
      Equal.cong(Gz.Gv, Bool, v => Gz.passed(v), Gz.dv_go(g, Gz.DvEnd{Gz.GzBadData{}}, n), Gz.GzBadData{}, DGE(g, Gz.GzBadData{}, n))

# one step of the drive and of decode_verified's run from the same request
# (inp: the file's array; the run's output array the tree T)
type StB<-q: Rr.Gq, -acc: List<&2, Dr.Wv>, -base: U64.U64, -inp: Array<U32>, -T: Arr.D.BT, -d: Nat, -pe: U32, -z: List<&2, U32>, -n: U32> is Type:
  BStopV{v: Gz.Gv, hv: {Gz.dv_step(q, inp, Arr.AR.toArr(T), d, base, pe, n) == Gz.DvEnd{v} : Gz.Dvs}, hp: {Gz.passed(v) == False{} : Bool}}
  BStopD{x: List<&2, Dr.Wv>, st: Rr.Rs, hd: {Dr.dstep(Rr.out_lim(), q, z, [], base, acc) == Dr.DEnd{x, st} : Dr.Ds}, hb: {Dr.bad(Dr.Dv{List.reverse(&2, Dr.Wv, x), st}) == False{} : Bool}}
  BGo{q2: Rr.Gq, acc2: List<&2, Dr.Wv>, base2: U64.U64, T2: Arr.D.BT, d2: Nat, pe2: U32, hd: {Dr.dstep(Rr.out_lim(), q, z, [], base, acc) == Dr.DQ{q2, [], base2, acc2} : Dr.Ds}, hv: {Gz.dv_step(q, inp, Arr.AR.toArr(T), d, base, pe, n) == Gz.DvQ{q2, inp, Arr.AR.toArr(T2), d2, base2, pe2} : Gz.Dvs}}

def STB.bad(st: Rr.Rs, -acc: List<&2, Dr.Wv>, -base: U64.U64, -inp: Array<U32>, -T: Arr.D.BT, -d: Nat, -pe: U32, -z: List<&2, U32>, -n: U32) -> StB<Rr.GBad{st}, acc, base, inp, T, d, pe, z, n>:
  match st:
    case Rr.RBadCrc{}:
      BStopV{Gz.GzBadCrc{}, {==}, {==}}
    case Rr.RBadSize{}:
      BStopV{Gz.GzBadSize{}, {==}, {==}}
    case Rr.RGo{}:
      BStopV{Gz.GzBadData{}, {==}, {==}}
    case Rr.RFull{}:
      BStopV{Gz.GzBadData{}, {==}, {==}}
    case Rr.RIn{}:
      BStopV{Gz.GzBadData{}, {==}, {==}}
    case Rr.RDone{}:
      BStopV{Gz.GzBadData{}, {==}, {==}}
    case Rr.RBadData{}:
      BStopV{Gz.GzBadData{}, {==}, {==}}

def STB.fill(+Din: Nat, +hd: {Nat.is_lt(Din, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+Din, 32n) == True{} : Bool}, +z: List<&2, U32>, +room: {Nat.is_lt(Pk.lenn(z), Lk.Bd(Din)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(z) : Nat}, -w: Array<U32>, +off: U64.U64, +st: U32, +kk: U32, s: Rr.Gs, +acc: List<&2, Dr.Wv>, +base: U64.U64, +T: Arr.D.BT, +d: Nat, +pe: U32, sw: Sigma<&2, &2, Arr.D.BT, x => {Arr.AR.toArr(x) == w : Array<U32>}>) -> StB<Rr.GFill{w, off, st, kk, s}, acc, base, Y2.AZ(Din, z), T, d, pe, z, n>:
  match sw:
    case (+t, +h):
      %h : StB<Rr.GFill{_, off, st, kk, s}, acc, base, Y2.AZ(Din, z), T, d, pe, z, n>
      BGo{Rr.gs_fed(Dr.put_bytes(List.take(&2, U32, List.drop(&2, U32, z, U64.to_nat(off)), U32.to_nat(kk)), Arr.AR.toArr(t), st), st, kk, s), acc, base, T, d, pe, {==}, FSTEP(Din, hd, h2, z, room, n, hn, t, off, st, kk, s, Arr.AR.toArr(T), d, base, pe)}

# the window's bytes, as the drive reads them
def wbs(+t: Arr.D.BT, +m: U32) -> List<&2, U32>:
  List.reverse(&2, U32, Y0.gbacc(Dr.get_bytes(U32.to_nat(m), Dr.Gb{Arr.AR.toArr(t), []}, 0)))

def DWT(+t: Arr.D.BT, +m: U32, eof: Bool, -s: Rr.Gs, +base: U64.U64, +acc: List<&2, Dr.Wv>, +lim: U32) -> {Dr.dw_win(Dr.get_bytes(U32.to_nat(m), Dr.Gb{Arr.AR.toArr(t), []}, 0), m, eof, s, [], base, acc, lim) == Dr.dw_win(Dr.Gb{Arr.AR.toArr(t), Y0.gbacc(Dr.get_bytes(U32.to_nat(m), Dr.Gb{Arr.AR.toArr(t), []}, 0))}, m, eof, s, [], base, acc, lim) : Dr.Ds}:
  Equal.cong(Dr.Gb, Dr.Ds, g => Dr.dw_win(g, m, eof, s, [], base, acc, lim), Dr.get_bytes(U32.to_nat(m), Dr.Gb{Arr.AR.toArr(t), []}, 0), Dr.Gb{Arr.AR.toArr(t), Y0.gbacc(Dr.get_bytes(U32.to_nat(m), Dr.Gb{Arr.AR.toArr(t), []}, 0))}, GBT(U32.to_nat(m), t, [], 0))

def STB.w2(+t: Arr.D.BT, +m: U32, s: Rr.Gs, -inp: Array<U32>, +acc: List<&2, Dr.Wv>, +base: U64.U64, +T: Arr.D.BT, +d: Nat, +pe: U32, -z: List<&2, U32>, +n: U32, wr: Wr<Gz.dv_win(U64.le(U64.add_u32(base, m), U64.from_u32(1073741824)), Arr.AR.toArr(t), m, False{}, s, inp, Arr.AR.toArr(T), d, base, pe), Rr.gs_next(Arr.AR.toArr(t), s, Rr.drop_for(m, 4294967295)), U64.add_u32(base, Rr.drop_for(m, 4294967295)), inp>) -> StB<Rr.GWin{Arr.AR.toArr(t), m, False{}, s}, acc, base, inp, T, d, pe, z, n>:
  match wr:
    case WBad{+h}:
      BStopV{Gz.GzBadData{}, h, {==}}
    case WGo{+T2, +D2, +p2, +h}:
      BGo{Rr.gs_next(Arr.AR.toArr(t), s, Rr.drop_for(m, 4294967295)), Dr.Wv{base, wbs(t, m)} <> acc, U64.add_u32(base, Rr.drop_for(m, 4294967295)), T2, D2, p2, DWT(t, m, False{}, s, base, acc, Rr.out_lim()), h}

def STB.win(eof: Bool, -w: Array<U32>, +m: U32, s: Rr.Gs, +Din: Nat, +z: List<&2, U32>, +n: U32, +acc: List<&2, Dr.Wv>, +base: U64.U64, +T: Arr.D.BT, +d: Nat, +pe: U32, sw: Sigma<&2, &2, Arr.D.BT, x => {Arr.AR.toArr(x) == w : Array<U32>}>) -> StB<Rr.GWin{w, m, eof, s}, acc, base, Y2.AZ(Din, z), T, d, pe, z, n>:
  match eof:
    case True{}:
      match sw:
        case (+t, +h):
          %h : StB<Rr.GWin{_, m, True{}, s}, acc, base, Y2.AZ(Din, z), T, d, pe, z, n>
          BStopD{Dr.Wv{base, wbs(t, m)} <> acc, Rr.RDone{}, DWT(t, m, True{}, s, base, acc, Rr.out_lim()), {==}}
    case False{}:
      match sw:
        case (+t, +h):
          %h : StB<Rr.GWin{_, m, False{}, s}, acc, base, Y2.AZ(Din, z), T, d, pe, z, n>
          STB.w2(t, m, s, Y2.AZ(Din, z), acc, base, T, d, pe, z, n, WSTEP(U64.le(U64.add_u32(base, m), U64.from_u32(1073741824)), t, m, s, Y2.AZ(Din, z), T, d, base, pe))

def STEPB(q: Rr.Gq, +acc: List<&2, Dr.Wv>, +base: U64.U64, +Din: Nat, +hd: {Nat.is_lt(Din, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+Din, 32n) == True{} : Bool}, +z: List<&2, U32>, +room: {Nat.is_lt(Pk.lenn(z), Lk.Bd(Din)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(z) : Nat}, +T: Arr.D.BT, +d: Nat, +pe: U32) -> StB<q, acc, base, Y2.AZ(Din, z), T, d, pe, z, n>:
  match q:
    case Rr.GBad{st}:
      STB.bad(st, acc, base, Y2.AZ(Din, z), T, d, pe, z, n)
    case Rr.GYield{s}:
      BGo{Rr.gs_go(s), acc, base, T, d, pe, {==}, {==}}
    case Rr.GFill{w, +off, +st, +kk, s}:
      STB.fill(Din, hd, h2, z, room, n, hn, w, off, st, kk, s, acc, base, T, d, pe, Gg.TOFS(w))
    case Rr.GWin{w, +m, eof, s}:
      STB.win(eof, w, m, s, Din, z, n, acc, base, T, d, pe, Gg.TOFS(w))

# Exported: when the drive stops at damage, so does decode_verified's run
def SB(+f: Nat, -q: Rr.Gq, +acc: List<&2, Dr.Wv>, +base: U64.U64, +Din: Nat, +hd: {Nat.is_lt(Din, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+Din, 32n) == True{} : Bool}, +z: List<&2, U32>, +room: {Nat.is_lt(Pk.lenn(z), Lk.Bd(Din)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(z) : Nat}, +T: Arr.D.BT, +d: Nat, +pe: U32, +hb: {Dr.bad(Dr.drive(f, Dr.DQ{q, [], base, acc}, z, Rr.out_lim())) == True{} : Bool}, w: StB<q, acc, base, Y2.AZ(Din, z), T, d, pe, z, n>) -> {Gz.passed(Gz.dv_go(f, Gz.DvQ{q, Y2.AZ(Din, z), Arr.AR.toArr(T), d, base, pe}, n)) == False{} : Bool}:
  match f:
    case 0n:
      {==}
    case 1n+(+g):
      match w:
        case BStopV{v, +hv, +hp}:
          Equal.trans(Bool, Gz.passed(Gz.dv_go(g, Gz.dv_step(q, Y2.AZ(Din, z), Arr.AR.toArr(T), d, base, pe, n), n)), Gz.passed(v), False{},
            Equal.trans(Bool, Gz.passed(Gz.dv_go(g, Gz.dv_step(q, Y2.AZ(Din, z), Arr.AR.toArr(T), d, base, pe, n), n)), Gz.passed(Gz.dv_go(g, Gz.DvEnd{v}, n)), Gz.passed(v),
              Equal.cong(Gz.Dvs, Bool, x => Gz.passed(Gz.dv_go(g, x, n)), Gz.dv_step(q, Y2.AZ(Din, z), Arr.AR.toArr(T), d, base, pe, n), Gz.DvEnd{v}, hv),
              Equal.cong(Gz.Gv, Bool, x => Gz.passed(x), Gz.dv_go(g, Gz.DvEnd{v}, n), v, DGE(g, v, n))),
            hp)
        case BStopD{+x, st, +hdd, +hbb}:
          +e = Equal.trans(Bool, Dr.bad(Dr.drive(g, Dr.dstep(Rr.out_lim(), q, z, [], base, acc), z, Rr.out_lim())), Dr.bad(Dr.drive(g, Dr.DEnd{x, st}, z, Rr.out_lim())), False{},
            Equal.cong(Dr.Ds, Bool, y => Dr.bad(Dr.drive(g, y, z, Rr.out_lim())), Dr.dstep(Rr.out_lim(), q, z, [], base, acc), Dr.DEnd{x, st}, hdd),
            Equal.trans(Bool, Dr.bad(Dr.drive(g, Dr.DEnd{x, st}, z, Rr.out_lim())), Dr.bad(Dr.Dv{List.reverse(&2, Dr.Wv, x), st}), False{},
              Equal.cong(Dr.Dv, Bool, y => Dr.bad(y), Dr.drive(g, Dr.DEnd{x, st}, z, Rr.out_lim()), Dr.Dv{List.reverse(&2, Dr.Wv, x), st}, DRE(g, x, st, z, Rr.out_lim())), hbb))
          Nt.clash.ft({Gz.passed(Gz.dv_go(1n+g, Gz.DvQ{q, Y2.AZ(Din, z), Arr.AR.toArr(T), d, base, pe}, n)) == False{} : Bool}, Equal.trans(Bool, False{}, Dr.bad(Dr.drive(g, Dr.dstep(Rr.out_lim(), q, z, [], base, acc), z, Rr.out_lim())), True{}, Equal.sym(Bool, Dr.bad(Dr.drive(g, Dr.dstep(Rr.out_lim(), q, z, [], base, acc), z, Rr.out_lim())), False{}, e), hb))
        case BGo{q2, +acc2, +base2, +T2, +d2, +pe2, +hdd, +hvv}:
          +hb2 = Equal.trans(Bool, Dr.bad(Dr.drive(g, Dr.DQ{q2, [], base2, acc2}, z, Rr.out_lim())), Dr.bad(Dr.drive(g, Dr.dstep(Rr.out_lim(), q, z, [], base, acc), z, Rr.out_lim())), True{},
            Equal.cong(Dr.Ds, Bool, y => Dr.bad(Dr.drive(g, y, z, Rr.out_lim())), Dr.DQ{q2, [], base2, acc2}, Dr.dstep(Rr.out_lim(), q, z, [], base, acc), Equal.sym(Dr.Ds, Dr.dstep(Rr.out_lim(), q, z, [], base, acc), Dr.DQ{q2, [], base2, acc2}, hdd)), hb)
          Equal.trans(Bool, Gz.passed(Gz.dv_go(g, Gz.dv_step(q, Y2.AZ(Din, z), Arr.AR.toArr(T), d, base, pe, n), n)), Gz.passed(Gz.dv_go(g, Gz.DvQ{q2, Y2.AZ(Din, z), Arr.AR.toArr(T2), d2, base2, pe2}, n)), False{},
            Equal.cong(Gz.Dvs, Bool, y => Gz.passed(Gz.dv_go(g, y, n)), Gz.dv_step(q, Y2.AZ(Din, z), Arr.AR.toArr(T), d, base, pe, n), Gz.DvQ{q2, Y2.AZ(Din, z), Arr.AR.toArr(T2), d2, base2, pe2}, hvv),
            SB(g, q2, acc2, base2, Din, hd, h2, z, room, n, hn, T2, d2, pe2, hb2, STEPB(q2, acc2, base2, Din, hd, h2, z, room, n, hn, T2, d2, pe2)))
