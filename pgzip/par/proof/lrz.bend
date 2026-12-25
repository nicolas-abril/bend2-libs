# The run invariant (PAR-PLAN.md 12, xpb 57's task 1): what holds of
# run.bend's decoder between two steps (Pz) and while a batch is read (Pw),
# along a drive. RQ: the start (QA); the dummy region's batch next (QB);
# the first batch next, the chain fresh (QC); the chain running (QD: lcr2's
# CRI at the junk Jall over the bytes the drive wrote, Wt, newest first;
# the rest of its batch; lvn's NV from the view it will end at to the next
# batch's start). The next batch's regions (XBF) and the batch being read
# (TBF) are run.bend's, as lrq's XB / TB. Proved: a step inside a batch
# (STEPD: lrd's CHAIN3, then lemp's EMP as EMPW), a batch's last read
# (TB3), the next batch's regions (DECB). No law.
import Base
import ../../../deflate/deflate.bend as D
import ../../../deflate/proof/spec.bend as S
import ../../../deflate/proof/reader.bend as Rd
import ../../../deflate/proof/stream.bend as St
import ../../../gzip-frame/reader.bend as Rr
import ../../../gzip-frame/proof/gs4.bend as R4
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/nat.bend as Nt
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/packed.bend as Pk
import ../../plan.bend as Pl
import ../chain.bend as C
import ../run.bend as Rn
import ../drive.bend as Dv
import ./lround.bend as Lr
import ./lres.bend as Rs
import ./lplace.bend as Lp
import ./lcw2.bend as Lcw2
import ./lrg.bend as Lrg
import ./lcr2.bend as Lcr2
import ./lrd.bend as Lrd
import ./lvw1.bend as Lw1
import ./lvw2.bend as Lw2
import ./lvw3.bend as Lw3
import ./lvw4.bend as Lw4
import ./lvn.bend as Lvn
import ./lemp.bend as Lemp
import ./lrq.bend as Lrq
import ./lbt.bend as Lb
import ./lswp2.bend as Lsw2
import ./lcw1.bend as Lcw1

# The records
# -----------

# Exported: the batch the chain goes through next is run.bend's (lrq's XB)
type XBF<-xs: List<&1, C.Sx>, -z: List<&2, U32>, -spec: Bool, -size: U32, -look: U32, -k: U32, -p: U32, -p2: U32> is Data:
  XF{cs: U32, cr: Lw4.CR<cs>, hx: {xs == Lrg.vsxs(z, Lw2.bvs(Lw2.kys(Rn.nreg(size, cs, k), z, spec, size, look, cs, p, 17n), spec, size, look, cs, p, 17n), 16384n, C.E0()) : List<&1, C.Sx>}, he: {p2 == Lrq.bnd(Rn.nreg(size, cs, k), cs, p) : U32}}

# Exported: the batch read is run.bend's (lrq's TB)
type TBF<-t: C.Rt, -z: List<&2, U32>, -spec: Bool, -size: U32, -look: U32, -k: U32, -p: U32, -p2: U32> is Data:
  TF{cs: U32, cr: Lw4.CR<cs>, ht: {t == Rn.rt_tree(32n, Lw3.rtq(z, spec, size, look, cs, 17n, Lw3.bps(Rn.nreg(size, cs, k), cs, p))) : C.Rt}, he: {p2 == Lrq.bnd(Rn.nreg(size, cs, k), cs, p) : U32}}

# Exported: a batch read is decoded into the next batch the chain goes
# through (lrq's DEC at TB)
def DECB(-t: C.Rt, +z: List<&2, U32>, +spec: Bool, +size: U32, +look: U32, +k: U32, +p: U32, +p2: U32, +tb: TBF<t, z, spec, size, look, k, p, p2>) -> XBF<Lrq.dec(t), z, spec, size, look, k, p, p2>:
  match tb:
    case TF{+cs, +cr, +ht, +he}:
      +n = Rn.nreg(size, cs, k)
      XF{cs, cr, Equal.trans(List<&1, C.Sx>, Lrq.dec(t), Lrq.dec(Rn.rt_tree(32n, Lw3.rtq(z, spec, size, look, cs, 17n, Lw3.bps(n, cs, p)))), Lrg.vsxs(z, Lw2.bvs(Lw2.kys(n, z, spec, size, look, cs, p, 17n), spec, size, look, cs, p, 17n), 16384n, C.E0()),
        Equal.cong(C.Rt, List<&1, C.Sx>, x => Lrq.dec(x), t, Rn.rt_tree(32n, Lw3.rtq(z, spec, size, look, cs, 17n, Lw3.bps(n, cs, p))), ht),
        Lw3.BATCHK(n, z, spec, size, look, cs, 17n, 16384n, C.E0(), p, Lrq.NRK(size, cs, k, 32n, {==}), Lb.NR.lo(size, cs, k))), he}

# Exported: the decoder's settings, as run.bend's start makes them
def GF(+cf: Rn.Cf, +z: List<&2, U32>) -> Data:
  Sigma<&2, &2, {Rn.cf_look(cf) == 130048 : U32}, _ => Sigma<&2, &2, {U32.to_nat(Rn.cf_size(cf)) == Pk.lenn(z) : Nat}, _ => {U32.is_lt(0, Rn.cf_size(cf)) == True{} : Bool}>>

# Exported: the run's state: c the chain, rest what is left of its batch,
# xs (from p to p2) the batch it goes through next, t (from p2 to p3) the
# batch read; Wt the bytes the drive wrote, newest first
type RQ<-c: C.Cb, -rest: List<&1, C.Sx>, -xs: List<&1, C.Sx>, -t: C.Rt, -spec: Bool, -p: U32, -p2: U32, -spec2: Bool, -p3: U32, -cf: Rn.Cf, -Wt: List<&2, U32>,
    -z: List<&2, U32>, -K: R4.Km, -out: List<&2, U32>, -e: Nat, -lim: U32, -e32: Nat> is Data:
  QA{ec: {c == C.start(Rn.depth()) : C.Cb}, er: {rest == [] : List<&1, C.Sx>}, ex: {xs == [] : List<&1, C.Sx>}, et: {t == Lrq.t0() : C.Rt}, h0: {p == 0 : U32}, h1: {p2 == 0 : U32}, h2: {p3 == 0 : U32}, ew: {Wt == [] : List<&2, U32>}}
  QB{ec: {c == C.start(Rn.depth()) : C.Cb}, er: {rest == [] : List<&1, C.Sx>}, ex: {xs == Lrq.dec(Lrq.t0()) : List<&1, C.Sx>}, h0: {p == 0 : U32}, h1: {p2 == 0 : U32},
     tb: TBF<t, z, spec2, Rn.cf_size(cf), Rn.cf_look(cf), Rn.cf_k(cf), p2, p3>, ew: {Wt == [] : List<&2, U32>}}
  QC{ec: {c == C.start(Rn.depth()) : C.Cb}, er: {rest == [] : List<&1, C.Sx>}, h0: {p == 0 : U32}, xb: XBF<xs, z, spec, Rn.cf_size(cf), Rn.cf_look(cf), Rn.cf_k(cf), p, p2>,
     tb: TBF<t, z, spec2, Rn.cf_size(cf), Rn.cf_look(cf), Rn.cf_k(cf), p2, p3>, ew: {Wt == [] : List<&2, U32>}}
  QD{w: Lcw2.Cw, j: Bool, d: Nat, I: Nat, N: Nat, n: U32, eof: Bool, P: Nat, v: Nat, base: U32, stop: U32, G: List<&2, U32>, m: Nat, son: Bool, vds: List<&2, Lrg.Vd>, Jall: List<&2, U32>, B: Nat, Tq: Lcr2.Vq,
     ec: {c == C.Cb{Lcw2.chw(w, d, z, I, N, n, e), base} : C.Cb}, er: {rest == Lcr2.rst(son, stop, Lrg.vsxs(z, vds, 16384n, 17n)) : List<&1, C.Sx>},
     cri: Lcr2.CRI(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, K, z, e, lim, S.p2(15n), List.append(&2, U32, Lk.rev_onto(Jall, []), out), Lk.lapp(Wt, Jall), 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, B, Tq),
     hB0: {Nat.is_lt(0n, B) == True{} : Bool}, nv: Lvn.NV<Tq, Rn.cf_size(cf), Rn.cf_look(cf), p>,
     xb: XBF<xs, z, spec, Rn.cf_size(cf), Rn.cf_look(cf), Rn.cf_k(cf), p, p2>, tb: TBF<t, z, spec2, Rn.cf_size(cf), Rn.cf_look(cf), Rn.cf_k(cf), p2, p3>}

# Exported: the invariant between two steps
def PZI(zz: Rn.Pz, +Wt: List<&2, U32>, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat) -> Data:
  match zz:
    case Rn.Pz{c, rest, b, l, +cf, t16}:
      match b:
        case Rn.Bt{+spec, +p, +p2, xs, fd, +spec2, +p3, t}:
          Sigma<&2, &2, GF(cf, z), _ => RQ<c, rest, xs, t, spec, p, p2, spec2, p3, cf, Wt, z, K, out, e, lim, e32>>

# Exported: and while a batch is read (the chain's batch done: rest [])
def PWI(w: Rn.Pw, +Wt: List<&2, U32>, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat) -> Data:
  match w:
    case Rn.Pw{c, b, st, tot0, +cf, t16, rq}:
      match b:
        case Rn.Bt{+spec, +p, +p2, xs, fd, +spec2, +p3, t}:
          Sigma<&2, &2, GF(cf, z), _ => RQ<c, [], xs, t, spec, p, p2, spec2, p3, cf, Wt, z, K, out, e, lim, e32>>

# The bytes written
# -----------------

def OUJK(+y: Arr.D.BT, +s: U32, +l1: U32, +t: List<&2, Lp.Od>, +W2: List<&2, U32>, +Wt: List<&2, U32>, +J: List<&2, U32>, +y2: Arr.D.BT, +ey: Nat, +Y: List<&2, U32>, +o0: List<&2, U32>, +W0: List<&2, U32>,
    +ha: {Arr.AR.toArr(y) == Arr.AR.toArr(y2) : Array<U32>}, +hb: {Rs.BA(ey, y2, Lk.lapp(Y, o0)) == True{} : Bool}, +hs: {U32.to_nat(s) == Pk.lenn(o0) : Nat}, +hl: {U32.to_nat(l1) == Pk.lenn(Y) : Nat}, +hw: {W2 == Lk.lapp(Y, W0) : List<&2, U32>},
    +r: Sigma<&2, &2, List<&2, U32>, Wt0 => Sigma<&2, &2, {W0 == Lk.lapp(Wt0, J) : List<&2, U32>}, _ => Lr.OU(Lp.ocd(t), Wt0, Wt)>>)
    -> Sigma<&2, &2, List<&2, U32>, Wt2 => Sigma<&2, &2, {W2 == Lk.lapp(Wt2, J) : List<&2, U32>}, _ => Lr.OU(Lp.ocd(Con{Lp.Od{y, s, l1}, t}), Wt2, Wt)>>:
  match r:
    case (+Wt0, +r1):
      match r1:
        case (+e0, +ou0):
          (Lk.lapp(Y, Wt0), (Equal.trans(List<&2, U32>, W2, Lk.lapp(Y, W0), Lk.lapp(Lk.lapp(Y, Wt0), J), hw,
            Equal.trans(List<&2, U32>, Lk.lapp(Y, W0), Lk.lapp(Y, Lk.lapp(Wt0, J)), Lk.lapp(Lk.lapp(Y, Wt0), J),
              Equal.cong(List<&2, U32>, List<&2, U32>, x => Lk.lapp(Y, x), W0, Lk.lapp(Wt0, J), e0),
              Equal.sym(List<&2, U32>, Lk.lapp(Lk.lapp(Y, Wt0), J), Lk.lapp(Y, Lk.lapp(Wt0, J)), Lk.lapp.assoc(Y, Wt0, J)))),
            (y2, (ey, (Y, (o0, (Wt0, (ha, (hb, (hs, (hl, ({==}, ou0))))))))))))

# Exported: pieces over Wt ++ J are pieces over Wt, then J
def OUJ(+l: List<&2, Lp.Od>, +W2: List<&2, U32>, +Wt: List<&2, U32>, +J: List<&2, U32>, +ou: Lr.OU(Lp.ocd(l), W2, Lk.lapp(Wt, J)))
    -> Sigma<&2, &2, List<&2, U32>, Wt2 => Sigma<&2, &2, {W2 == Lk.lapp(Wt2, J) : List<&2, U32>}, _ => Lr.OU(Lp.ocd(l), Wt2, Wt)>>:
  match l:
    case Nil{}:
      (Wt, (ou, {==}))
    case Con{+o, +t}:
      match o:
        case Lp.Od{+y, +s, +l1}:
          match ou:
            case (+y2, +u1):
              match u1:
                case (+ey, +u2):
                  match u2:
                    case (+Y, +u3):
                      match u3:
                        case (+o0, +u4):
                          match u4:
                            case (+W0, +u5):
                              match u5:
                                case (+ha, +u6):
                                  match u6:
                                    case (+hb, +u7):
                                      match u7:
                                        case (+hs, +u8):
                                          match u8:
                                            case (+hl, +u9):
                                              match u9:
                                                case (+hw, +ou2):
                                                  OUJK(y, s, l1, t, W2, Wt, J, y2, ey, Y, o0, W0, ha, hb, hs, hl, hw, OUJ(t, W0, Wt, J, ou2))

# The pieces emptied
# ------------------

# Exported: what EMPW gives: the bytes Wt2 (newest first) of the pieces on
# Wt, and CRI with no pieces over them
def EMR(+w: Lcw2.Cw, +j: Bool, +d: Nat, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +P: Nat, +v: Nat, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat, +son: Bool, +vds: List<&2, Lrg.Vd>, +Wt: List<&2, U32>, +Jall: List<&2, U32>, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +B: Nat, +Tq: Lcr2.Vq) -> Data:
  Sigma<&2, &2, List<&2, U32>, Wt2 => Sigma<&2, &2, Lr.OU(Lp.ocd(Lemp.wl(w)), Wt2, Wt), _ => Lcr2.CRI(Lcr2.Cz{Lemp.w0(w), j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, K, z, e, lim, S.p2(15n), List.append(&2, U32, Lk.rev_onto(Jall, []), out), Lk.lapp(Wt2, Jall), 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, B, Tq)>>

def EMPW3(+w: Lcw2.Cw, +j: Bool, +d: Nat, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +P: Nat, +v: Nat, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat, +son: Bool, +vds: List<&2, Lrg.Vd>, +Wt: List<&2, U32>, +Jall: List<&2, U32>, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +B: Nat, +Tq: Lcr2.Vq, +W2: List<&2, U32>, +cri2: Lcr2.CRI(Lcr2.Cz{Lemp.w0(w), j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, K, z, e, lim, S.p2(15n), List.append(&2, U32, Lk.rev_onto(Jall, []), out), W2, 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, B, Tq),
    +r: Sigma<&2, &2, List<&2, U32>, Wt2 => Sigma<&2, &2, {W2 == Lk.lapp(Wt2, Jall) : List<&2, U32>}, _ => Lr.OU(Lp.ocd(Lemp.wl(w)), Wt2, Wt)>>)
    -> EMR(w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds, Wt, Jall, z, K, out, e, lim, e32, B, Tq):
  match r:
    case (+Wt2, +r1):
      match r1:
        case (+eW, +ou2):
          (Wt2, (ou2, (%eW : Lcr2.CRI(Lcr2.Cz{Lemp.w0(w), j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, K, z, e, lim, S.p2(15n), List.append(&2, U32, Lk.rev_onto(Jall, []), out), _, 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, B, Tq); cri2)))

def EMPW2(+w: Lcw2.Cw, +j: Bool, +d: Nat, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +P: Nat, +v: Nat, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat, +son: Bool, +vds: List<&2, Lrg.Vd>, +Wt: List<&2, U32>, +Jall: List<&2, U32>, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +B: Nat, +Tq: Lcr2.Vq,
    +r: Sigma<&2, &2, List<&2, U32>, W2 => Sigma<&2, &2, Lr.OU(Lp.ocd(Lemp.wl(w)), W2, Lk.lapp(Wt, Jall)), _ => Lcr2.CRI(Lcr2.Cz{Lemp.w0(w), j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, K, z, e, lim, S.p2(15n), List.append(&2, U32, Lk.rev_onto(Jall, []), out), W2, 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, B, Tq)>>)
    -> EMR(w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds, Wt, Jall, z, K, out, e, lim, e32, B, Tq):
  match r:
    case (+W2, +r1):
      match r1:
        case (+ou, +cri2):
          EMPW3(w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds, Wt, Jall, z, K, out, e, lim, e32, B, Tq, W2, cri2, OUJ(Lemp.wl(w), W2, Wt, Jall, ou))

# Exported: run.bend's outs on a chain state with CRI over Wt (lemp's EMP)
def EMPW(+w: Lcw2.Cw, +j: Bool, +d: Nat, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +P: Nat, +v: Nat, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat, +son: Bool, +vds: List<&2, Lrg.Vd>, +Wt: List<&2, U32>, +Jall: List<&2, U32>, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +B: Nat, +Tq: Lcr2.Vq, +cri: Lcr2.CRI(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, K, z, e, lim, S.p2(15n), List.append(&2, U32, Lk.rev_onto(Jall, []), out), Lk.lapp(Wt, Jall), 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, B, Tq))
    -> EMR(w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds, Wt, Jall, z, K, out, e, lim, e32, B, Tq):
  EMPW2(w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds, Wt, Jall, z, K, out, e, lim, e32, B, Tq, Lemp.EMP(w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds, K, z, e, lim, S.p2(15n), List.append(&2, U32, Lk.rev_onto(Jall, []), out), Lk.lapp(Wt, Jall), 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, B, Tq, cri))

# The steps' answers
# ------------------

# Exported: what holds at the decoder's end: the reader is done (RDone),
# the step's pieces l, and the bytes written after them (newest first) are
# the output's, reversed (lfi2's LDI is its chain side)
def FINI(xs: List<&1, C.Oc>, zz: Rn.Pz, st: Rr.Rs, +Wt: List<&2, U32>, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat) -> Data:
  Sigma<&2, &2, {st == Rr.RDone{} : Rr.Rs}, _ =>
  Sigma<&2, &2, List<&2, Lp.Od>, l => Sigma<&2, &2, {xs == List.reverse(&1, C.Oc, Lp.ocd(l)) : List<&1, C.Oc>}, _ =>
  Sigma<&2, &2, List<&2, U32>, Wt2 => Sigma<&2, &2, Lr.OU(Lp.ocd(l), Wt2, Wt), _ => {Wt2 == St.onto(out, []) : List<&2, U32>}>>>>>

# Exported: a step's bytes: the pieces l, the bytes Wt2 newest first after
# them, the decoder after it; or the end
def NXI(n: Rn.Nx, +Wt: List<&2, U32>, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat) -> Data:
  match n:
    case Rn.Nx{xs, zz, st}:
      match st:
        case Rr.RGo{}:
          Sigma<&2, &2, List<&2, Lp.Od>, l => Sigma<&2, &2, {xs == List.reverse(&1, C.Oc, Lp.ocd(l)) : List<&1, C.Oc>}, _ =>
            Sigma<&2, &2, List<&2, U32>, Wt2 => Sigma<&2, &2, Lr.OU(Lp.ocd(l), Wt2, Wt), _ => PZI(zz, Wt2, z, K, out, e, lim, e32)>>>>
        case r:
          FINI(xs, zz, r, Wt, z, K, out, e, lim, e32)

# Exported: run.bend's answer
def SPI(s: Rn.Sp, +Wt: List<&2, U32>, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat) -> Data:
  match s:
    case Rn.SOut{n}:
      NXI(n, Wt, z, K, out, e, lim, e32)
    case Rn.SIn{w}:
      PWI(w, Wt, z, K, out, e, lim, e32)

# The chain's own step (rest Con)
# -------------------------------

# run.bend's run at the chain's lim and e
def EQRUN(+F: Nat, -rest: List<&1, C.Sx>, -c: C.Cb, -rest2: List<&1, C.Sx>, -c2: C.Cb, +lim: U32, +e: Nat, +er: {rest == rest2 : List<&1, C.Sx>}, +ec: {c == c2 : C.Cb}, +hlim: {lim == Rn.lim() : U32}, +he: {e == Rn.depth() : Nat})
    -> {Rn.run(rest, c, F) == C.chain(U32.to_nat(256), F, rest2, c2, lim, e) : C.Cr}:
  +R = U32.to_nat(256)
  Equal.trans(C.Cr, Rn.run(rest, c, F), C.chain(R, F, rest2, c, Rn.lim(), Rn.depth()), C.chain(R, F, rest2, c2, lim, e),
    Equal.cong(List<&1, C.Sx>, C.Cr, r => C.chain(R, F, r, c, Rn.lim(), Rn.depth()), rest, rest2, er),
    Equal.trans(C.Cr, C.chain(R, F, rest2, c, Rn.lim(), Rn.depth()), C.chain(R, F, rest2, c2, Rn.lim(), Rn.depth()), C.chain(R, F, rest2, c2, lim, e),
      Equal.cong(C.Cb, C.Cr, x => C.chain(R, F, rest2, x, Rn.lim(), Rn.depth()), c, c2, ec),
      Equal.trans(C.Cr, C.chain(R, F, rest2, c2, Rn.lim(), Rn.depth()), C.chain(R, F, rest2, c2, lim, Rn.depth()), C.chain(R, F, rest2, c2, lim, e),
        Equal.cong(U32, C.Cr, x => C.chain(R, F, rest2, c2, x, Rn.depth()), Rn.lim(), lim, Equal.sym(U32, lim, Rn.lim(), hlim)),
        Equal.cong(Nat, C.Cr, x => C.chain(R, F, rest2, c2, lim, x), Rn.depth(), e, Equal.sym(Nat, e, Rn.depth(), he)))))

# MOREW once the pieces are emptied: the step's answer, w taken apart
def MOREX(+w: Lcw2.Cw, +j: Bool, +d: Nat, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +P: Nat, +v: Nat, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat, +son: Bool, +vds: List<&2, Lrg.Vd>, +h: Bool,
    +spec: Bool, +p: U32, +p2: U32, xs: List<&1, C.Sx>, fd: Pl.Found, +spec2: Bool, +p3: U32, t: C.Rt, l: Rn.Lp, +cf: Rn.Cf, +t16: Nat,
    +Wt: List<&2, U32>, +Wt2: List<&2, U32>, +Jall: List<&2, U32>, +B: Nat, +Tq: Lcr2.Vq, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat,
    +gf: GF(cf, z), +cri: Lcr2.CRI(Lcr2.Cz{Lemp.w0(w), j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, K, z, e, lim, S.p2(15n), List.append(&2, U32, Lk.rev_onto(Jall, []), out), Lk.lapp(Wt2, Jall), 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, B, Tq),
    +ou: Lr.OU(Lp.ocd(Lemp.wl(w)), Wt2, Wt), +hB0: {Nat.is_lt(0n, B) == True{} : Bool}, +nv: Lvn.NV<Tq, Rn.cf_size(cf), Rn.cf_look(cf), p>,
    +xb: XBF<xs, z, spec, Rn.cf_size(cf), Rn.cf_look(cf), Rn.cf_k(cf), p, p2>, +tb: TBF<t, z, spec2, Rn.cf_size(cf), Rn.cf_look(cf), Rn.cf_k(cf), p2, p3>)
    -> NXI(Rn.more(Lcr2.crz(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, z, e, 16384n, 17n, h), Rn.Bt{spec, p, p2, xs, fd, spec2, p3, t}, l, cf, t16), Wt, z, K, out, e, lim, e32):
  match w:
    case Lcw2.WI{+cs}:
      match cs:
        case Lsw2.Cs{+x, +pp, +ll, +crc, +cnt, +total, +from, +em, +eofr, +s}:
          (ll, ({==}, (Wt2, (ou, (gf, QD{Lemp.w0(Lcw2.WI{Lsw2.Cs{x, pp, ll, crc, cnt, total, from, em, eofr, s}}), j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds, Jall, B, Tq, {==}, {==}, cri, hB0, nv, xb, tb})))))
    case Lcw2.WJ{+cj}:
      match cj:
        case Lcw1.Cj{+x, +pp, +ll, +y, +crc, +cnt, +total, +from, +em, +eofr}:
          (ll, ({==}, (Wt2, (ou, (gf, QD{Lemp.w0(Lcw2.WJ{Lcw1.Cj{x, pp, ll, y, crc, cnt, total, from, em, eofr}}), j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds, Jall, B, Tq, {==}, {==}, cri, hB0, nv, xb, tb})))))

# a chain state's step bytes, its pieces emptied (lemp's EMP): QD again
def MOREW(+w: Lcw2.Cw, +j: Bool, +d: Nat, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +P: Nat, +v: Nat, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat, +son: Bool, +vds: List<&2, Lrg.Vd>, +h: Bool,
    +spec: Bool, +p: U32, +p2: U32, xs: List<&1, C.Sx>, fd: Pl.Found, +spec2: Bool, +p3: U32, t: C.Rt, l: Rn.Lp, +cf: Rn.Cf, +t16: Nat,
    +Wt: List<&2, U32>, +Jall: List<&2, U32>, +B: Nat, +Tq: Lcr2.Vq, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat,
    +gf: GF(cf, z), +r: EMR(w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds, Wt, Jall, z, K, out, e, lim, e32, B, Tq),
    +hB0: {Nat.is_lt(0n, B) == True{} : Bool}, +nv: Lvn.NV<Tq, Rn.cf_size(cf), Rn.cf_look(cf), p>,
    +xb: XBF<xs, z, spec, Rn.cf_size(cf), Rn.cf_look(cf), Rn.cf_k(cf), p, p2>, +tb: TBF<t, z, spec2, Rn.cf_size(cf), Rn.cf_look(cf), Rn.cf_k(cf), p2, p3>)
    -> NXI(Rn.more(Lcr2.crz(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, z, e, 16384n, 17n, h), Rn.Bt{spec, p, p2, xs, fd, spec2, p3, t}, l, cf, t16), Wt, z, K, out, e, lim, e32):
  match r:
    case (+Wt2, +r1):
      match r1:
        case (+ou2, +cri2):
          MOREX(w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds, h, spec, p, p2, xs, fd, spec2, p3, t, l, cf, t16, Wt, Wt2, Jall, B, Tq, z, K, out, e, lim, e32, gf, cri2, ou2, hB0, nv, xb, tb)

# Exported: CRI after rounds with junk J2 from CRI at the junk J
def NRM(+cz: Lcr2.Cz, +J: List<&2, U32>, +J2: List<&2, U32>, +Wt: List<&2, U32>, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +B: Nat, +Tq: Lcr2.Vq,
    +cri: Lcr2.CRI(cz, K, z, e, lim, S.p2(15n), List.append(&2, U32, Lk.rev_onto(J2, []), List.append(&2, U32, Lk.rev_onto(J, []), out)), Lk.lapp(Lk.lapp(Wt, J), J2), 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, B, Tq))
    -> Lcr2.CRI(cz, K, z, e, lim, S.p2(15n), List.append(&2, U32, Lk.rev_onto(Lk.lapp(J, J2), []), out), Lk.lapp(Wt, Lk.lapp(J, J2)), 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, B, Tq):
  (%Lk.lapp.assoc(Wt, J, J2) : Lcr2.CRI(cz, K, z, e, lim, S.p2(15n), List.append(&2, U32, Lk.rev_onto(Lk.lapp(J, J2), []), out), _, 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, B, Tq);
    (%Lrd.OJJ(J, J2, out) : Lcr2.CRI(cz, K, z, e, lim, S.p2(15n), _, Lk.lapp(Lk.lapp(Wt, J), J2), 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, B, Tq); cri))

def STEPD2(-c: C.Cb, -x: C.Sx, -tl: List<&1, C.Sx>, +spec: Bool, +p: U32, +p2: U32, xs: List<&1, C.Sx>, fd: Pl.Found, +spec2: Bool, +p3: U32, t: C.Rt, l: Rn.Lp, +cf: Rn.Cf, +t16: Nat, +Wt: List<&2, U32>, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +hk: {R4.isok(K) == True{} : Bool}, +e15: Nat, +h15: {e15 == 15n : Nat}, +hQ: {S.p2(e15) == S.p2(15n) : Nat}, +pq: U32, +hp: {U32.to_nat(pq) == S.p2(15n) : Nat}, +hp32: {pq == 32768 : U32}, +h32e: {e32 == 32n : Nat}, +he: {e == Rn.depth() : Nat}, +hlim: {lim == Rn.lim() : U32},
    +w: Lcw2.Cw, +j: Bool, +d: Nat, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +P: Nat, +v: Nat, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat, +son: Bool, +vds: List<&2, Lrg.Vd>, +Jall: List<&2, U32>, +B: Nat, +Tq: Lcr2.Vq,
    +ec: {c == C.Cb{Lcw2.chw(w, d, z, I, N, n, e), base} : C.Cb}, +er: {Con{x, tl} == Lcr2.rst(son, stop, Lrg.vsxs(z, vds, 16384n, 17n)) : List<&1, C.Sx>},
    +gf: GF(cf, z), +cri: Lcr2.CRI(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, K, z, e, lim, S.p2(15n), List.append(&2, U32, Lk.rev_onto(Jall, []), out), Lk.lapp(Wt, Jall), 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, B, Tq),
    +hB0: {Nat.is_lt(0n, B) == True{} : Bool}, +nv: Lvn.NV<Tq, Rn.cf_size(cf), Rn.cf_look(cf), p>,
    +xb: XBF<xs, z, spec, Rn.cf_size(cf), Rn.cf_look(cf), Rn.cf_k(cf), p, p2>, +tb: TBF<t, z, spec2, Rn.cf_size(cf), Rn.cf_look(cf), Rn.cf_k(cf), p2, p3>,
    +rr: Sigma<&2, &2, {C.chain(U32.to_nat(256), Rn.fuel_of(cf), Lcr2.rst(son, stop, Lrg.vsxs(z, vds, 16384n, 17n)), C.Cb{Lcw2.chw(w, d, z, I, N, n, e), base}, lim, e) == C.ch_rounds(U32.to_nat(256), Lcr2.crz(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, z, e, 16384n, 17n, False{}), Rn.fuel_of(cf), lim, e) : C.Cr}, _ => Lrd.RO3<U32.to_nat(256), Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, False{}, K, z, e, lim, S.p2(15n), List.append(&2, U32, Lk.rev_onto(Jall, []), out), Lk.lapp(Wt, Jall), 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, B, Tq, Rn.fuel_of(cf)>>)
    -> NXI(Rn.more(Rn.run(Con{x, tl}, c, Rn.fuel_of(cf)), Rn.Bt{spec, p, p2, xs, fd, spec2, p3, t}, l, cf, t16), Wt, z, K, out, e, lim, e32):
  match rr:
    case (+eqC, +ro):
      match ro:
        case Lrd.RD{+J2, +cz3, +h3, +eq3, +cri3, +le3, +st3}:
          match cz3:
            case Lcr2.Cz{+w3, +j3, +d3, +I3, +N3, +n3, +eof3, +P3, +v3, +base3, +stop3, +G3, +m3, +son3, +vds3}:
              +F = Rn.fuel_of(cf)
              +Et = Equal.trans(C.Cr, Rn.run(Con{x, tl}, c, F), C.chain(U32.to_nat(256), F, Lcr2.rst(son, stop, Lrg.vsxs(z, vds, 16384n, 17n)), C.Cb{Lcw2.chw(w, d, z, I, N, n, e), base}, lim, e), Lcr2.crz(Lcr2.Cz{w3, j3, d3, I3, N3, n3, eof3, P3, v3, base3, stop3, G3, m3, son3, vds3}, z, e, 16384n, 17n, h3), EQRUN(F, Con{x, tl}, c, Lcr2.rst(son, stop, Lrg.vsxs(z, vds, 16384n, 17n)), C.Cb{Lcw2.chw(w, d, z, I, N, n, e), base}, lim, e, er, ec, hlim, he),
                Equal.trans(C.Cr, C.chain(U32.to_nat(256), F, Lcr2.rst(son, stop, Lrg.vsxs(z, vds, 16384n, 17n)), C.Cb{Lcw2.chw(w, d, z, I, N, n, e), base}, lim, e), C.ch_rounds(U32.to_nat(256), Lcr2.crz(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, z, e, 16384n, 17n, False{}), F, lim, e), Lcr2.crz(Lcr2.Cz{w3, j3, d3, I3, N3, n3, eof3, P3, v3, base3, stop3, G3, m3, son3, vds3}, z, e, 16384n, 17n, h3), eqC, eq3))
              (%Equal.sym(C.Cr, Rn.run(Con{x, tl}, c, F), Lcr2.crz(Lcr2.Cz{w3, j3, d3, I3, N3, n3, eof3, P3, v3, base3, stop3, G3, m3, son3, vds3}, z, e, 16384n, 17n, h3), Et) : NXI(Rn.more(_, Rn.Bt{spec, p, p2, xs, fd, spec2, p3, t}, l, cf, t16), Wt, z, K, out, e, lim, e32);
                MOREW(w3, j3, d3, I3, N3, n3, eof3, P3, v3, base3, stop3, G3, m3, son3, vds3, h3, spec, p, p2, xs, fd, spec2, p3, t, l, cf, t16, Wt, Lk.lapp(Jall, J2), B, Tq, z, K, out, e, lim, e32, gf,
                  EMPW(w3, j3, d3, I3, N3, n3, eof3, P3, v3, base3, stop3, G3, m3, son3, vds3, Wt, Lk.lapp(Jall, J2), z, K, out, e, lim, e32, B, Tq,
                    NRM(Lcr2.Cz{w3, j3, d3, I3, N3, n3, eof3, P3, v3, base3, stop3, G3, m3, son3, vds3}, Jall, J2, Wt, z, K, out, e, lim, e32, B, Tq, cri3)), hB0, nv, xb, tb))

# Exported: QD's step with the rest of its batch (run.bend's next at rest
# Con): lrd's CHAIN3, then MOREW
def STEPD(-c: C.Cb, -x: C.Sx, -tl: List<&1, C.Sx>, +spec: Bool, +p: U32, +p2: U32, xs: List<&1, C.Sx>, fd: Pl.Found, +spec2: Bool, +p3: U32, t: C.Rt, l: Rn.Lp, +cf: Rn.Cf, +t16: Nat, +Wt: List<&2, U32>, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +hk: {R4.isok(K) == True{} : Bool}, +e15: Nat, +h15: {e15 == 15n : Nat}, +hQ: {S.p2(e15) == S.p2(15n) : Nat}, +pq: U32, +hp: {U32.to_nat(pq) == S.p2(15n) : Nat}, +hp32: {pq == 32768 : U32}, +h32e: {e32 == 32n : Nat}, +he: {e == Rn.depth() : Nat}, +hlim: {lim == Rn.lim() : U32},
    +w: Lcw2.Cw, +j: Bool, +d: Nat, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +P: Nat, +v: Nat, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat, +son: Bool, +vds: List<&2, Lrg.Vd>, +Jall: List<&2, U32>, +B: Nat, +Tq: Lcr2.Vq,
    +ec: {c == C.Cb{Lcw2.chw(w, d, z, I, N, n, e), base} : C.Cb}, +er: {Con{x, tl} == Lcr2.rst(son, stop, Lrg.vsxs(z, vds, 16384n, 17n)) : List<&1, C.Sx>},
    +gf: GF(cf, z), +cri: Lcr2.CRI(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, K, z, e, lim, S.p2(15n), List.append(&2, U32, Lk.rev_onto(Jall, []), out), Lk.lapp(Wt, Jall), 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, B, Tq),
    +hB0: {Nat.is_lt(0n, B) == True{} : Bool}, +nv: Lvn.NV<Tq, Rn.cf_size(cf), Rn.cf_look(cf), p>,
    +xb: XBF<xs, z, spec, Rn.cf_size(cf), Rn.cf_look(cf), Rn.cf_k(cf), p, p2>, +tb: TBF<t, z, spec2, Rn.cf_size(cf), Rn.cf_look(cf), Rn.cf_k(cf), p2, p3>)
    -> NXI(Rn.more(Rn.run(Con{x, tl}, c, Rn.fuel_of(cf)), Rn.Bt{spec, p, p2, xs, fd, spec2, p3, t}, l, cf, t16), Wt, z, K, out, e, lim, e32):
  +F = Rn.fuel_of(cf)
  +R = U32.to_nat(256)
  +O1 = List.append(&2, U32, Lk.rev_onto(Jall, []), out)
  +W1 = Lk.lapp(Wt, Jall)
  STEPD2(c, x, tl, spec, p, p2, xs, fd, spec2, p3, t, l, cf, t16, Wt, z, K, out, e, lim, e32, hk, e15, h15, hQ, pq, hp, hp32, h32e, he, hlim, w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds, Jall, B, Tq, ec, er, gf, cri, hB0, nv, xb, tb,
    Lrd.CHAIN3(R, w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds, K, z, e, lim, S.p2(15n), O1, W1, 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, B, Tq, F, hk, hB0, {==}, e15, h15, hQ, pq, hp, hp32, h32e, cri))

# A batch's reads
# ---------------

# Exported: a batch's last read: the tree run_b decodes is run.bend's batch
# from the first read's p3 (lrq's FED0Q's TB)
def TB3(c: C.Cb, +bspec: Bool, +bp: U32, +bp2: U32, xs: List<&1, C.Sx>, +fd: Pl.Found, +bspec2: Bool, +bp3: U32, t: C.Rt, +st: Pl.PSt, +tot0: U32, +cf: Rn.Cf, +t16: Nat,
    +spec: Bool, +cs: U32, +q3: U32, -got: List<&1, C.Rg>, +p: U32, +z: List<&2, U32>,
    +h: Lrq.PWQ(Rn.Pw{c, Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, st, tot0, cf, t16, Rn.Rq{spec, cs, q3, got, p, 0n}}, z))
    -> TBF<Rn.rt_tree(32n, Rn.rt_leaves(Con{Rn.region(spec, Rn.cf_size(cf), cs, p, Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p), Dv.slice(z, D.pick(U32.is_eq(Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p), 0), 0, p), Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p))), got}, [])), z, spec, Rn.cf_size(cf), Rn.cf_look(cf), Rn.cf_k(cf), bp3, (p + cs : U32)>:
  match h:
    case (+hb, +r2):
      match hb:
        case (+hl, +hbq):
          match r2:
            case (+cr, +r3):
              match r3:
                case (+hq, +r4):
                  match r4:
                    case (+eq, +eb):
                      +size = Rn.cf_size(cf)
                      +look = Rn.cf_look(cf)
                      +k = Rn.cf_k(cf)
                      +VN = Rn.vw_n(size, look, cs, p)
                      +NR = Rn.nreg(size, cs, k)
                      +e1 = Equal.trans(List<&1, C.Rt>, Rn.rt_leaves(got, [C.RLeaf{Rn.region(spec, size, cs, p, VN, Dv.slice(z, D.pick(U32.is_eq(VN, 0), 0, p), VN))}]), Rn.rt_leaves(got, [C.RLeaf{Rn.region(spec, size, cs, p, VN, Lw1.vwa(z, p, VN, 17n))}]), Lw3.rtq(z, spec, size, look, cs, 17n, Lw3.bps(NR, cs, q3)),
                        Equal.cong(Array<U32>, List<&1, C.Rt>, a => Rn.rt_leaves(got, [C.RLeaf{Rn.region(spec, size, cs, p, VN, a)}]), Dv.slice(z, D.pick(U32.is_eq(VN, 0), 0, p), VN), Lw1.vwa(z, p, VN, 17n), Lrq.SLV(z, p, VN, Lrq.VNB(size, look, cs, p, cr, hl))),
                        eq)
                      +e2 = Equal.trans(List<&1, C.Rt>, Rn.rt_leaves(got, [C.RLeaf{Rn.region(spec, size, cs, p, VN, Dv.slice(z, D.pick(U32.is_eq(VN, 0), 0, p), VN))}]), Lw3.rtq(z, spec, size, look, cs, 17n, Lw3.bps(NR, cs, q3)), Lw3.rtq(z, spec, size, look, cs, 17n, Lw3.bps(NR, cs, bp3)), e1,
                        Equal.cong(U32, List<&1, C.Rt>, q => Lw3.rtq(z, spec, size, look, cs, 17n, Lw3.bps(NR, cs, q)), q3, bp3, hq))
                      TF{cs, cr, Equal.cong(List<&1, C.Rt>, C.Rt, ll => Rn.rt_tree(32n, ll), Rn.rt_leaves(got, [C.RLeaf{Rn.region(spec, size, cs, p, VN, Dv.slice(z, D.pick(U32.is_eq(VN, 0), 0, p), VN))}]), Lw3.rtq(z, spec, size, look, cs, 17n, Lw3.bps(NR, cs, bp3)), e2),
                        Equal.trans(U32, (p + cs : U32), Lrq.bnd(NR, cs, q3), Lrq.bnd(NR, cs, bp3), eb, Equal.cong(U32, U32, q => Lrq.bnd(NR, cs, q), q3, bp3, hq))}

def main() -> Unit:
  Unit{}
