# par_ends' measures (PAR-PLAN.md 12, xpb 63; no law). lrz's run invariant
# with a bound M on the chain's measure (rqm: lcr2's mes at QD, 0 before the
# chain runs): PZB / NXB / SPB beside lrz's PZI / NXI / SPI. STCM: a step
# inside a batch (rest not empty, so lcr2's fin is False) lowers the bound
# (lrd's RO3: the measure falls). ENDQS: at a batch's end with the next
# batch at or past the input's end, run.bend's answer is not going (lnd's
# ENDK: RDone). TAGT: before that, run.bend's answer is a read (nreg >= 1).
# The node functions (isin, stat, projo) are the walk's (lpe2).
import Base
import ../../../deflate/deflate.bend as D
import ../../../deflate/proof/spec.bend as S
import ../../../deflate/proof/stream.bend as St
import ../../../gzip-frame/reader.bend as Rr
import ../../../gzip-frame/proof/gs4.bend as R4
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/nat.bend as Nt
import ../../../proof-kit/lists.bend as Lk
import ../../plan.bend as Pl
import ../chain.bend as C
import ../run.bend as Rn
import ../drive.bend as Dv
import ./lround.bend as Lr
import ./lplace.bend as Lp
import ./lcw2.bend as Lcw2
import ./lrg.bend as Lrg
import ./lcr2.bend as Lcr2
import ./lrd.bend as Lrd
import ./lvn.bend as Lvn
import ./lemp.bend as Lemp
import ./lrz.bend as Lrz
import ./lrz2.bend as Lrz2
import ./lce.bend as Lce
import ./lfi2.bend as Lfi2
import ./lnd.bend as Lnd
import ./lswp2.bend as Lsw2
import ./lcw1.bend as Lcw1
import ./lbt.bend as Lb
import ./lbt2.bend as Lb2
import ./ljn.bend as Ljn

# The nodes
# ---------

# Exported: a read under way
def isin(s: Rn.Sp) -> Bool:
  match s:
    case Rn.SIn{w}:
      True{}
    case Rn.SOut{n}:
      False{}

def nstat(n: Rn.Nx) -> Rr.Rs:
  match n:
    case Rn.Nx{xs, p, st}:
      st

# Exported: an answer's status (a read: going)
def stat(s: Rn.Sp) -> Rr.Rs:
  match s:
    case Rn.SIn{w}:
      Rr.RGo{}
    case Rn.SOut{n}:
      nstat(n)

# Exported: an answer's bytes
def projo(s: Rn.Sp) -> List<&2, U32>:
  match s:
    case Rn.SIn{w}:
      []
    case Rn.SOut{n}:
      match n:
        case Rn.Nx{xs, p, st}:
          Dv.oc_bytes(xs)

# Exported: a going status is RGo
def GRGO(st: Rr.Rs, +h: {Dv.going(st) == True{} : Bool}) -> {st == Rr.RGo{} : Rr.Rs}:
  match st:
    case Rr.RGo{}:
      {==}
    case Rr.RFull{}:
      Nt.clash.ft({Rr.RFull{} == Rr.RGo{} : Rr.Rs}, h)
    case Rr.RIn{}:
      Nt.clash.ft({Rr.RIn{} == Rr.RGo{} : Rr.Rs}, h)
    case Rr.RDone{}:
      Nt.clash.ft({Rr.RDone{} == Rr.RGo{} : Rr.Rs}, h)
    case Rr.RBadCrc{}:
      Nt.clash.ft({Rr.RBadCrc{} == Rr.RGo{} : Rr.Rs}, h)
    case Rr.RBadSize{}:
      Nt.clash.ft({Rr.RBadSize{} == Rr.RGo{} : Rr.Rs}, h)
    case Rr.RBadData{}:
      Nt.clash.ft({Rr.RBadData{} == Rr.RGo{} : Rr.Rs}, h)

# The bounded invariant
# ---------------------

# Exported: the run state's measure (QD: the chain's, lcr2's mes at the
# output after the junk; 0 before the chain runs)
def rqm(-c: C.Cb, -rest: List<&1, C.Sx>, -xs: List<&1, C.Sx>, -t: C.Rt, -spec: Bool, -p: U32, -p2: U32, -spec2: Bool, -p3: U32, -cf: Rn.Cf, -Wt: List<&2, U32>,
    +z: List<&2, U32>, -K: R4.Km, +out: List<&2, U32>, +e: Nat, -lim: U32, -e32: Nat, +rq: Lrz.RQ<c, rest, xs, t, spec, p, p2, spec2, p3, cf, Wt, z, K, out, e, lim, e32>) -> Nat:
  match rq:
    case Lrz.QA{+ec, +er, +ex, +et, +h0, +h1, +h2, +ew}:
      0n
    case Lrz.QB{+ec, +er, +ex, +h0, +h1, +tb, +ew}:
      0n
    case Lrz.QC{+ec, +er, +h0, +xb, +tb, +ew}:
      0n
    case Lrz.QD{+w, +j, +d, +I, +N, +n, +eof, +P, +v, +base, +stop, +G, +m, +son, +vds, +Jall, +B, +Tq, +ec, +er, +cri, +hB0, +nv, +xb, +tb}:
      Lcr2.mes(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, z, e, List.append(&2, U32, Lk.rev_onto(Jall, []), out), B)

# Exported: lrz's PZI with the measure below M
def PZB(zz: Rn.Pz, +Wt: List<&2, U32>, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +M: Nat) -> Data:
  match zz:
    case Rn.Pz{c, rest, b, l, +cf, t16}:
      match b:
        case Rn.Bt{+spec, +p, +p2, xs, fd, +spec2, +p3, t}:
          Sigma<&2, &2, Lrz.GF(cf, z), _ => Sigma<&2, &2, Lrz.RQ<c, rest, xs, t, spec, p, p2, spec2, p3, cf, Wt, z, K, out, e, lim, e32>, rq => {Nat.is_lt(rqm(c, rest, xs, t, spec, p, p2, spec2, p3, cf, Wt, z, K, out, e, lim, e32, rq), M) == True{} : Bool}>>

# Exported: lrz's NXI with PZB
def NXB(n: Rn.Nx, +Wt: List<&2, U32>, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +M: Nat) -> Data:
  match n:
    case Rn.Nx{xs, zz, st}:
      match st:
        case Rr.RGo{}:
          Sigma<&2, &2, List<&2, Lp.Od>, l => Sigma<&2, &2, {xs == List.reverse(&1, C.Oc, Lp.ocd(l)) : List<&1, C.Oc>}, _ =>
            Sigma<&2, &2, List<&2, U32>, Wt2 => Sigma<&2, &2, Lr.OU(Lp.ocd(l), Wt2, Wt), _ => PZB(zz, Wt2, z, K, out, e, lim, e32, M)>>>>
        case r:
          Lrz.FINI(xs, zz, r, Wt, z, K, out, e, lim, e32)

# Exported: lrz's SPI with NXB
def SPB(s: Rn.Sp, +Wt: List<&2, U32>, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +M: Nat) -> Data:
  match s:
    case Rn.SOut{n}:
      NXB(n, Wt, z, K, out, e, lim, e32, M)
    case Rn.SIn{w}:
      Lrz.PWI(w, Wt, z, K, out, e, lim, e32)

# A step inside a batch
# ---------------------

# a rest that is not empty leaves a view or SOn: fin is False
def FINF(-w: Lcw2.Cw, -j: Bool, -d: Nat, -I: Nat, -N: Nat, -n: U32, -eof: Bool, -P: Nat, -v: Nat, -base: U32, -stop: U32, -G: List<&2, U32>, -m: Nat, +son: Bool, +vds: List<&2, Lrg.Vd>, +z: List<&2, U32>, -x: C.Sx, -tl: List<&1, C.Sx>,
    +er: {Con{x, tl} == Lcr2.rst(son, stop, Lrg.vsxs(z, vds, 16384n, 17n)) : List<&1, C.Sx>}) -> {Lcr2.fin(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}) == False{} : Bool}:
  match son:
    case True{}:
      {==}
    case False{}:
      match vds:
        case Nil{}:
          Nt.clash.ft({True{} == False{} : Bool}, Ljn.CNIL(x, tl, er))
        case Con{+h, +tv}:
          {==}

# lrz's MOREX with the bound
def MOREXM(+w: Lcw2.Cw, +j: Bool, +d: Nat, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +P: Nat, +v: Nat, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat, +son: Bool, +vds: List<&2, Lrg.Vd>, +h: Bool,
    +spec: Bool, +p: U32, +p2: U32, xs: List<&1, C.Sx>, fd: Pl.Found, +spec2: Bool, +p3: U32, t: C.Rt, l: Rn.Lp, +cf: Rn.Cf, +t16: Nat,
    +Wt: List<&2, U32>, +Wt2: List<&2, U32>, +Jall: List<&2, U32>, +B: Nat, +Tq: Lcr2.Vq, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat,
    +gf: Lrz.GF(cf, z), +cri: Lcr2.CRI(Lcr2.Cz{Lemp.w0(w), j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, K, z, e, lim, S.p2(15n), List.append(&2, U32, Lk.rev_onto(Jall, []), out), Lk.lapp(Wt2, Jall), 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, B, Tq),
    +ou: Lr.OU(Lp.ocd(Lemp.wl(w)), Wt2, Wt), +hB0: {Nat.is_lt(0n, B) == True{} : Bool}, +nv: Lvn.NV<Tq, Rn.cf_size(cf), Rn.cf_look(cf), p>,
    +xb: Lrz.XBF<xs, z, spec, Rn.cf_size(cf), Rn.cf_look(cf), Rn.cf_k(cf), p, p2>, +tb: Lrz.TBF<t, z, spec2, Rn.cf_size(cf), Rn.cf_look(cf), Rn.cf_k(cf), p2, p3>,
    +M: Nat, +hb: {Nat.is_lt(Lcr2.mes(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, z, e, List.append(&2, U32, Lk.rev_onto(Jall, []), out), B), M) == True{} : Bool})
    -> NXB(Rn.more(Lcr2.crz(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, z, e, 16384n, 17n, h), Rn.Bt{spec, p, p2, xs, fd, spec2, p3, t}, l, cf, t16), Wt, z, K, out, e, lim, e32, M):
  match w:
    case Lcw2.WI{+cs}:
      match cs:
        case Lsw2.Cs{+x, +pp, +ll, +crc, +cnt, +total, +from, +em, +eofr, +s}:
          (ll, ({==}, (Wt2, (ou, (gf, (Lrz.QD{Lemp.w0(Lcw2.WI{Lsw2.Cs{x, pp, ll, crc, cnt, total, from, em, eofr, s}}), j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds, Jall, B, Tq, {==}, {==}, cri, hB0, nv, xb, tb}, hb))))))
    case Lcw2.WJ{+cj}:
      match cj:
        case Lcw1.Cj{+x, +pp, +ll, +y, +crc, +cnt, +total, +from, +em, +eofr}:
          (ll, ({==}, (Wt2, (ou, (gf, (Lrz.QD{Lemp.w0(Lcw2.WJ{Lcw1.Cj{x, pp, ll, y, crc, cnt, total, from, em, eofr}}), j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds, Jall, B, Tq, {==}, {==}, cri, hB0, nv, xb, tb}, hb))))))

# lrz's MOREW with the bound
def MOREWM(+w: Lcw2.Cw, +j: Bool, +d: Nat, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +P: Nat, +v: Nat, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat, +son: Bool, +vds: List<&2, Lrg.Vd>, +h: Bool,
    +spec: Bool, +p: U32, +p2: U32, xs: List<&1, C.Sx>, fd: Pl.Found, +spec2: Bool, +p3: U32, t: C.Rt, l: Rn.Lp, +cf: Rn.Cf, +t16: Nat,
    +Wt: List<&2, U32>, +Jall: List<&2, U32>, +B: Nat, +Tq: Lcr2.Vq, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat,
    +gf: Lrz.GF(cf, z), +r: Lrz.EMR(w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds, Wt, Jall, z, K, out, e, lim, e32, B, Tq),
    +hB0: {Nat.is_lt(0n, B) == True{} : Bool}, +nv: Lvn.NV<Tq, Rn.cf_size(cf), Rn.cf_look(cf), p>,
    +xb: Lrz.XBF<xs, z, spec, Rn.cf_size(cf), Rn.cf_look(cf), Rn.cf_k(cf), p, p2>, +tb: Lrz.TBF<t, z, spec2, Rn.cf_size(cf), Rn.cf_look(cf), Rn.cf_k(cf), p2, p3>,
    +M: Nat, +hb: {Nat.is_lt(Lcr2.mes(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, z, e, List.append(&2, U32, Lk.rev_onto(Jall, []), out), B), M) == True{} : Bool})
    -> NXB(Rn.more(Lcr2.crz(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, z, e, 16384n, 17n, h), Rn.Bt{spec, p, p2, xs, fd, spec2, p3, t}, l, cf, t16), Wt, z, K, out, e, lim, e32, M):
  match r:
    case (+Wt2, +r1):
      match r1:
        case (+ou2, +cri2):
          MOREXM(w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds, h, spec, p, p2, xs, fd, spec2, p3, t, l, cf, t16, Wt, Wt2, Jall, B, Tq, z, K, out, e, lim, e32, gf, cri2, ou2, hB0, nv, xb, tb, M, hb)

# lrz's STEPD2 with the bound: the rounds' measure falls (RO3's st: 256
# rounds, the flag False, fin False), so the next state's is below f3
def STEPD2M(-c: C.Cb, -x: C.Sx, -tl: List<&1, C.Sx>, +spec: Bool, +p: U32, +p2: U32, xs: List<&1, C.Sx>, fd: Pl.Found, +spec2: Bool, +p3: U32, t: C.Rt, l: Rn.Lp, +cf: Rn.Cf, +t16: Nat, +Wt: List<&2, U32>, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +hk: {R4.isok(K) == True{} : Bool}, +e15: Nat, +h15: {e15 == 15n : Nat}, +hQ: {S.p2(e15) == S.p2(15n) : Nat}, +pq: U32, +hp: {U32.to_nat(pq) == S.p2(15n) : Nat}, +hp32: {pq == 32768 : U32}, +h32e: {e32 == 32n : Nat}, +he: {e == Rn.depth() : Nat}, +hlim: {lim == Rn.lim() : U32},
    +w: Lcw2.Cw, +j: Bool, +d: Nat, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +P: Nat, +v: Nat, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat, +son: Bool, +vds: List<&2, Lrg.Vd>, +Jall: List<&2, U32>, +B: Nat, +Tq: Lcr2.Vq,
    +ec: {c == C.Cb{Lcw2.chw(w, d, z, I, N, n, e), base} : C.Cb}, +er: {Con{x, tl} == Lcr2.rst(son, stop, Lrg.vsxs(z, vds, 16384n, 17n)) : List<&1, C.Sx>},
    +gf: Lrz.GF(cf, z), +cri: Lcr2.CRI(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, K, z, e, lim, S.p2(15n), List.append(&2, U32, Lk.rev_onto(Jall, []), out), Lk.lapp(Wt, Jall), 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, B, Tq),
    +hB0: {Nat.is_lt(0n, B) == True{} : Bool}, +nv: Lvn.NV<Tq, Rn.cf_size(cf), Rn.cf_look(cf), p>,
    +xb: Lrz.XBF<xs, z, spec, Rn.cf_size(cf), Rn.cf_look(cf), Rn.cf_k(cf), p, p2>, +tb: Lrz.TBF<t, z, spec2, Rn.cf_size(cf), Rn.cf_look(cf), Rn.cf_k(cf), p2, p3>, +f3: Nat, +hM: {Nat.is_lt(Lcr2.mes(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, z, e, List.append(&2, U32, Lk.rev_onto(Jall, []), out), B), 1n+f3) == True{} : Bool},
    +rr: Sigma<&2, &2, {C.chain(U32.to_nat(256), Rn.fuel_of(cf), Lcr2.rst(son, stop, Lrg.vsxs(z, vds, 16384n, 17n)), C.Cb{Lcw2.chw(w, d, z, I, N, n, e), base}, lim, e) == C.ch_rounds(U32.to_nat(256), Lcr2.crz(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, z, e, 16384n, 17n, False{}), Rn.fuel_of(cf), lim, e) : C.Cr}, _ => Lrd.RO3<U32.to_nat(256), Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, False{}, K, z, e, lim, S.p2(15n), List.append(&2, U32, Lk.rev_onto(Jall, []), out), Lk.lapp(Wt, Jall), 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, B, Tq, Rn.fuel_of(cf)>>)
    -> NXB(Rn.more(Rn.run(Con{x, tl}, c, Rn.fuel_of(cf)), Rn.Bt{spec, p, p2, xs, fd, spec2, p3, t}, l, cf, t16), Wt, z, K, out, e, lim, e32, f3):
  match rr:
    case (+eqC, +ro):
      match ro:
        case Lrd.RD{+J2, +cz3, +h3, +eq3, +cri3, +le3, +st3}:
          match cz3:
            case Lcr2.Cz{+w3, +j3, +d3, +I3, +N3, +n3, +eof3, +P3, +v3, +base3, +stop3, +G3, +m3, +son3, +vds3}:
              +F = Rn.fuel_of(cf)
              +A = Lcr2.mes(Lcr2.Cz{w3, j3, d3, I3, N3, n3, eof3, P3, v3, base3, stop3, G3, m3, son3, vds3}, z, e, List.append(&2, U32, Lk.rev_onto(J2, []), List.append(&2, U32, Lk.rev_onto(Jall, []), out)), B)
              +M0 = Lcr2.mes(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, z, e, List.append(&2, U32, Lk.rev_onto(Jall, []), out), B)
              +hfin = FINF(w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds, z, x, tl, er)
              +hlt : {Nat.is_lt(A, M0) == True{} : Bool} = (%hfin : {Bool.or(Lcr2.nr(U32.to_nat(256), False{}), Bool.or(_, Nat.is_lt(A, M0))) == True{} : Bool}; st3)
              +A2 = Lcr2.mes(Lcr2.Cz{w3, j3, d3, I3, N3, n3, eof3, P3, v3, base3, stop3, G3, m3, son3, vds3}, z, e, List.append(&2, U32, Lk.rev_onto(Lk.lapp(Jall, J2), []), out), B)
              +hlt2 : {Nat.is_lt(A2, M0) == True{} : Bool} = (%Lrd.OJJ(Jall, J2, out) : {Nat.is_lt(Lcr2.mes(Lcr2.Cz{w3, j3, d3, I3, N3, n3, eof3, P3, v3, base3, stop3, G3, m3, son3, vds3}, z, e, _, B), M0) == True{} : Bool}; hlt)
              +hb3 = Nt.LTLE(A2, M0, f3, hlt2, hM)
              +Et = Equal.trans(C.Cr, Rn.run(Con{x, tl}, c, F), C.chain(U32.to_nat(256), F, Lcr2.rst(son, stop, Lrg.vsxs(z, vds, 16384n, 17n)), C.Cb{Lcw2.chw(w, d, z, I, N, n, e), base}, lim, e), Lcr2.crz(Lcr2.Cz{w3, j3, d3, I3, N3, n3, eof3, P3, v3, base3, stop3, G3, m3, son3, vds3}, z, e, 16384n, 17n, h3), Lrz.EQRUN(F, Con{x, tl}, c, Lcr2.rst(son, stop, Lrg.vsxs(z, vds, 16384n, 17n)), C.Cb{Lcw2.chw(w, d, z, I, N, n, e), base}, lim, e, er, ec, hlim, he),
                Equal.trans(C.Cr, C.chain(U32.to_nat(256), F, Lcr2.rst(son, stop, Lrg.vsxs(z, vds, 16384n, 17n)), C.Cb{Lcw2.chw(w, d, z, I, N, n, e), base}, lim, e), C.ch_rounds(U32.to_nat(256), Lcr2.crz(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, z, e, 16384n, 17n, False{}), F, lim, e), Lcr2.crz(Lcr2.Cz{w3, j3, d3, I3, N3, n3, eof3, P3, v3, base3, stop3, G3, m3, son3, vds3}, z, e, 16384n, 17n, h3), eqC, eq3))
              (%Equal.sym(C.Cr, Rn.run(Con{x, tl}, c, F), Lcr2.crz(Lcr2.Cz{w3, j3, d3, I3, N3, n3, eof3, P3, v3, base3, stop3, G3, m3, son3, vds3}, z, e, 16384n, 17n, h3), Et) : NXB(Rn.more(_, Rn.Bt{spec, p, p2, xs, fd, spec2, p3, t}, l, cf, t16), Wt, z, K, out, e, lim, e32, f3);
                MOREWM(w3, j3, d3, I3, N3, n3, eof3, P3, v3, base3, stop3, G3, m3, son3, vds3, h3, spec, p, p2, xs, fd, spec2, p3, t, l, cf, t16, Wt, Lk.lapp(Jall, J2), B, Tq, z, K, out, e, lim, e32, gf,
                  Lrz.EMPW(w3, j3, d3, I3, N3, n3, eof3, P3, v3, base3, stop3, G3, m3, son3, vds3, Wt, Lk.lapp(Jall, J2), z, K, out, e, lim, e32, B, Tq,
                    Lrz.NRM(Lcr2.Cz{w3, j3, d3, I3, N3, n3, eof3, P3, v3, base3, stop3, G3, m3, son3, vds3}, Jall, J2, Wt, z, K, out, e, lim, e32, B, Tq, cri3)), hB0, nv, xb, tb, f3, hb3))

# lrz's STEPD with the bound
def STEPDM(-c: C.Cb, -x: C.Sx, -tl: List<&1, C.Sx>, +spec: Bool, +p: U32, +p2: U32, xs: List<&1, C.Sx>, fd: Pl.Found, +spec2: Bool, +p3: U32, t: C.Rt, l: Rn.Lp, +cf: Rn.Cf, +t16: Nat, +Wt: List<&2, U32>, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +hk: {R4.isok(K) == True{} : Bool}, +e15: Nat, +h15: {e15 == 15n : Nat}, +hQ: {S.p2(e15) == S.p2(15n) : Nat}, +pq: U32, +hp: {U32.to_nat(pq) == S.p2(15n) : Nat}, +hp32: {pq == 32768 : U32}, +h32e: {e32 == 32n : Nat}, +he: {e == Rn.depth() : Nat}, +hlim: {lim == Rn.lim() : U32},
    +w: Lcw2.Cw, +j: Bool, +d: Nat, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +P: Nat, +v: Nat, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat, +son: Bool, +vds: List<&2, Lrg.Vd>, +Jall: List<&2, U32>, +B: Nat, +Tq: Lcr2.Vq,
    +ec: {c == C.Cb{Lcw2.chw(w, d, z, I, N, n, e), base} : C.Cb}, +er: {Con{x, tl} == Lcr2.rst(son, stop, Lrg.vsxs(z, vds, 16384n, 17n)) : List<&1, C.Sx>},
    +gf: Lrz.GF(cf, z), +cri: Lcr2.CRI(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, K, z, e, lim, S.p2(15n), List.append(&2, U32, Lk.rev_onto(Jall, []), out), Lk.lapp(Wt, Jall), 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, B, Tq),
    +hB0: {Nat.is_lt(0n, B) == True{} : Bool}, +nv: Lvn.NV<Tq, Rn.cf_size(cf), Rn.cf_look(cf), p>,
    +xb: Lrz.XBF<xs, z, spec, Rn.cf_size(cf), Rn.cf_look(cf), Rn.cf_k(cf), p, p2>, +tb: Lrz.TBF<t, z, spec2, Rn.cf_size(cf), Rn.cf_look(cf), Rn.cf_k(cf), p2, p3>, +f3: Nat, +hM: {Nat.is_lt(Lcr2.mes(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, z, e, List.append(&2, U32, Lk.rev_onto(Jall, []), out), B), 1n+f3) == True{} : Bool})
    -> NXB(Rn.more(Rn.run(Con{x, tl}, c, Rn.fuel_of(cf)), Rn.Bt{spec, p, p2, xs, fd, spec2, p3, t}, l, cf, t16), Wt, z, K, out, e, lim, e32, f3):
  STEPD2M(c, x, tl, spec, p, p2, xs, fd, spec2, p3, t, l, cf, t16, Wt, z, K, out, e, lim, e32, hk, e15, h15, hQ, pq, hp, hp32, h32e, he, hlim, w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds, Jall, B, Tq, ec, er, gf, cri, hB0, nv, xb, tb, f3, hM,
    Lrd.CHAIN3(U32.to_nat(256), w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds, K, z, e, lim, S.p2(15n), List.append(&2, U32, Lk.rev_onto(Jall, []), out), Lk.lapp(Wt, Jall), 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, B, Tq, Rn.fuel_of(cf), hk, hB0, {==}, e15, h15, hQ, pq, hp, hp32, h32e, cri))

# Exported: run.bend's next inside a batch (rest Con) from PZB below 1 + f3:
# NXB below f3
def STCM(-c: C.Cb, -x: C.Sx, -tl: List<&1, C.Sx>, +spec: Bool, +p: U32, +p2: U32, xs: List<&1, C.Sx>, fd: Pl.Found, +spec2: Bool, +p3: U32, t: C.Rt, l: Rn.Lp, +cf: Rn.Cf, +t16: Nat, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +S: Nat, +C: Nat, +gl: Ljn.GL<z, K, out, e, lim, e32, S, C>, +Wt2: List<&2, U32>, +f3: Nat,
    +hzB: PZB(Rn.Pz{c, Con{x, tl}, Rn.Bt{spec, p, p2, xs, fd, spec2, p3, t}, l, cf, t16}, Wt2, z, K, out, e, lim, e32, 1n+f3))
    -> SPB(Rn.next(Rn.Pz{c, Con{x, tl}, Rn.Bt{spec, p, p2, xs, fd, spec2, p3, t}, l, cf, t16}), Wt2, z, K, out, e, lim, e32, f3):
  match gl:
    case Ljn.GL{+hk, +e15, +h15, +hQ, +pq, +hp, +hp32, +h32e, +he, +hlim, +hz, +Pc, +vv, +cfx, +hv, +hzv, +hLL, +ch, +e31, +h31, +hC, +hW}:
      match hzB:
        case (+gf, +r1):
          match r1:
            case (+rq, +hb):
              match rq:
                case Lrz.QA{+ec, +er, +ex, +et, +h0, +h1, +h2, +ew}:
                  Nt.clash.ft(SPB(Rn.next(Rn.Pz{c, Con{x, tl}, Rn.Bt{spec, p, p2, xs, fd, spec2, p3, t}, l, cf, t16}), Wt2, z, K, out, e, lim, e32, f3), Ljn.CNIL(x, tl, er))
                case Lrz.QB{+ec, +er, +ex, +h0, +h1, +tb, +ew}:
                  Nt.clash.ft(SPB(Rn.next(Rn.Pz{c, Con{x, tl}, Rn.Bt{spec, p, p2, xs, fd, spec2, p3, t}, l, cf, t16}), Wt2, z, K, out, e, lim, e32, f3), Ljn.CNIL(x, tl, er))
                case Lrz.QC{+ec, +er, +h0, +xb, +tb, +ew}:
                  Nt.clash.ft(SPB(Rn.next(Rn.Pz{c, Con{x, tl}, Rn.Bt{spec, p, p2, xs, fd, spec2, p3, t}, l, cf, t16}), Wt2, z, K, out, e, lim, e32, f3), Ljn.CNIL(x, tl, er))
                case Lrz.QD{+w, +j, +d, +I, +N, +n, +eof, +P, +v, +base, +stop, +G, +m, +son, +vds, +Jall, +B, +Tq, +ec, +er, +cri, +hB0, +nv, +xb, +tb}:
                  STEPDM(c, x, tl, spec, p, p2, xs, fd, spec2, p3, t, l, cf, t16, Wt2, z, K, out, e, lim, e32, hk, e15, h15, hQ, pq, hp, hp32, h32e, he, hlim, w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds, Jall, B, Tq, ec, er, gf, cri, hB0, nv, xb, tb, f3, hb)

# The end
# -------

# lfi2's GL's equation: run.bend's last is RDone
def ENDGL(-c0: C.Ch, +base: U32, -b: Rn.Bt, +l: Rn.Lp, +cf: Rn.Cf, +t16: Nat, +Wb: List<&2, U32>, +ob: List<&2, U32>,
    +gl: Lfi2.GL(Rn.last(C.Cb{c0, base}, b, l, cf, t16), b, l, cf, t16, Wb, ob)) -> {Dv.going(nstat(Rn.last(C.Cb{c0, base}, b, l, cf, t16))) == False{} : Bool}:
  match gl:
    case (+l0, +g1):
      match g1:
        case (+eq, +g2):
          Equal.cong(Rn.Nx, Bool, x => Dv.going(nstat(x)), Rn.last(C.Cb{c0, base}, b, l, cf, t16), Rn.Nx{List.reverse(&1, C.Oc, Lp.ocd(l0)), Rn.Pz{C.start(4n), [], b, l, cf, t16}, Rr.RDone{}}, eq)

# lnd's ENDD: run.bend's last at QD's end is not going (lfi2's GL: RDone)
def ENDDS(-c: C.Cb, +bspec: Bool, +bp: U32, +bp2: U32, xs: List<&1, C.Sx>, +fd: Pl.Found, +bspec2: Bool, +bp3: U32, t: C.Rt, +l: Rn.Lp, +cf: Rn.Cf, +t16: Nat,
    +Wt: List<&2, U32>, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +hk: {R4.isok(K) == True{} : Bool}, +e31: Nat, +h31: {e31 == 31n : Nat},
    +hn: {U32.is_le(Rn.cf_size(cf), bp) == True{} : Bool}, +hlk: {Rn.cf_look(cf) == 130048 : U32},
    +w: Lcw2.Cw, +j: Bool, +d: Nat, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +P: Nat, +v: Nat, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat, +son: Bool, +vds: List<&2, Lrg.Vd>, +Jall: List<&2, U32>, +B: Nat, +Tq: Lcr2.Vq,
    +ec: {c == C.Cb{Lcw2.chw(w, d, z, I, N, n, e), base} : C.Cb}, +er: {[] == Lcr2.rst(son, stop, Lrg.vsxs(z, vds, 16384n, 17n)) : List<&1, C.Sx>},
    +cri: Lcr2.CRI(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, K, z, e, lim, S.p2(15n), List.append(&2, U32, Lk.rev_onto(Jall, []), out), Lk.lapp(Wt, Jall), 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, B, Tq),
    +nv: Lvn.NV<Tq, Rn.cf_size(cf), Rn.cf_look(cf), bp>)
    -> {Dv.going(nstat(Rn.last(c, Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, l, cf, t16))) == False{} : Bool}:
  +O1 = List.append(&2, U32, Lk.rev_onto(Jall, []), out)
  +W1 = Lk.lapp(Wt, Jall)
  +hr = Equal.sym(List<&1, C.Sx>, [], Lcr2.rst(son, stop, Lrg.vsxs(z, vds, 16384n, 17n)), er)
  +eT = Lce.END(w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds, K, z, e, lim, S.p2(15n), O1, W1, 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, B, Tq, cri, hr)
  +cri0 = Lrz2.ENDZ(w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds, K, z, e, lim, S.p2(15n), O1, W1, 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, B, Tq, hr, cri)
  +ef = Lnd.ENDV(Tq, Rn.cf_size(cf), Rn.cf_look(cf), bp, nv, hn, hlk, I, N, eof, base, stop, eT, e31, h31)
  (%Equal.sym(C.Cb, c, C.Cb{Lcw2.chw(w, d, z, I, N, n, e), base}, ec) : {Dv.going(nstat(Rn.last(_, Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, l, cf, t16))) == False{} : Bool};
    ENDGL(Lcw2.chw(w, d, z, I, N, n, e), base, Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, l, cf, t16, W1, O1,
      Lnd.ENDK(w, j, d, I, N, n, eof, P, v, base, stop, G, m, K, z, e, lim, S.p2(15n), O1, W1, 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, B, Tq, e31, h31, ef, cri0, hk,
        Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, l, cf, t16)))

# lnd's ENDR: QA / QB / QC cannot be at the end (p = 0 < size)
def ENDRS(-c: C.Cb, +bspec: Bool, +bp: U32, +bp2: U32, xs: List<&1, C.Sx>, +fd: Pl.Found, +bspec2: Bool, +bp3: U32, t: C.Rt, +l: Rn.Lp, +cf: Rn.Cf, +t16: Nat,
    +Wt: List<&2, U32>, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +hk: {R4.isok(K) == True{} : Bool}, +e31: Nat, +h31: {e31 == 31n : Nat},
    +hn: {U32.is_le(Rn.cf_size(cf), bp) == True{} : Bool}, +gf: Lrz.GF(cf, z), +rq: Lrz.RQ<c, [], xs, t, bspec, bp, bp2, bspec2, bp3, cf, Wt, z, K, out, e, lim, e32>)
    -> {Dv.going(nstat(Rn.last(c, Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, l, cf, t16))) == False{} : Bool}:
  match gf:
    case (+hlk, +g1):
      match g1:
        case (+hsz, +hpos):
          match rq:
            case Lrz.QA{+ec, +er, +ex, +et, +h0, +h1, +h2, +ew}:
              Nt.clash.ft({Dv.going(nstat(Rn.last(c, Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, l, cf, t16))) == False{} : Bool}, Lnd.ZB(Rn.cf_size(cf), bp, h0, hpos, hn))
            case Lrz.QB{+ec, +er, +ex, +h0, +h1, +tb, +ew}:
              Nt.clash.ft({Dv.going(nstat(Rn.last(c, Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, l, cf, t16))) == False{} : Bool}, Lnd.ZB(Rn.cf_size(cf), bp, h0, hpos, hn))
            case Lrz.QC{+ec, +er, +h0, +xb, +tb, +ew}:
              Nt.clash.ft({Dv.going(nstat(Rn.last(c, Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, l, cf, t16))) == False{} : Bool}, Lnd.ZB(Rn.cf_size(cf), bp, h0, hpos, hn))
            case Lrz.QD{+w, +j, +d, +I, +N, +n, +eof, +P, +v, +base, +stop, +G, +m, +son, +vds, +Jall, +B, +Tq, +ec, +er, +cri, +hB0, +nv, +xb, +tb}:
              ENDDS(c, bspec, bp, bp2, xs, fd, bspec2, bp3, t, l, cf, t16, Wt, z, K, out, e, lim, e32, hk, e31, h31, hn, hlk, w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds, Jall, B, Tq, ec, er, cri, nv)

def TURNS(end: Bool, +hend: {end == True{} : Bool}, -c: C.Cb, +bspec: Bool, +bp: U32, +bp2: U32, -xs: List<&1, C.Sx>, +fd: Pl.Found, +bspec2: Bool, +bp3: U32, -t: C.Rt, +l: Rn.Lp, +cf: Rn.Cf, +t16: Nat,
    +r: {Dv.going(nstat(Rn.last(c, Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, l, cf, t16))) == False{} : Bool})
    -> {Dv.going(stat(Rn.turn(end, c, Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, l, cf, t16))) == False{} : Bool}:
  match end:
    case True{}:
      r
    case False{}:
      Nt.clash.ft({Dv.going(stat(Rn.turn(False{}, c, Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, l, cf, t16))) == False{} : Bool}, hend)

# Exported: run.bend's next at a batch's end (rest []) with the next batch
# at or past the input's end is not going
def ENDQS(-c: C.Cb, +bspec: Bool, +bp: U32, +bp2: U32, xs: List<&1, C.Sx>, +fd: Pl.Found, +bspec2: Bool, +bp3: U32, t: C.Rt, +l: Rn.Lp, +cf: Rn.Cf, +t16: Nat,
    +Wt: List<&2, U32>, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +hk: {R4.isok(K) == True{} : Bool}, +e31: Nat, +h31: {e31 == 31n : Nat},
    +hn: {U32.is_le(Rn.cf_size(cf), bp) == True{} : Bool}, +hz: Lrz.PZI(Rn.Pz{c, [], Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, l, cf, t16}, Wt, z, K, out, e, lim, e32))
    -> {Dv.going(stat(Rn.next(Rn.Pz{c, [], Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, l, cf, t16}))) == False{} : Bool}:
  match hz:
    case (+gf, +rq):
      TURNS(U32.is_le(Rn.cf_size(cf), bp), hn, c, bspec, bp, bp2, xs, fd, bspec2, bp3, t, l, cf, t16,
        ENDRS(c, bspec, bp, bp2, xs, fd, bspec2, bp3, t, l, cf, t16, Wt, z, K, out, e, lim, e32, hk, e31, h31, hn, gf, rq))

# The next batch's first read
# ---------------------------

def ISA(n: Nat, -c: C.Cb, -b: Rn.Bt, +st: Pl.PSt, +tot0: U32, +cf: Rn.Cf, +t16: Nat, +spec: Bool, +cs: U32, +p3: U32, +L: Nat, +e: {n == 1n+L : Nat})
    -> {isin(Rn.asked(n, c, b, st, tot0, cf, t16, spec, cs, p3, [], p3)) == True{} : Bool}:
  match n:
    case 0n:
      Nt.clash0({isin(Rn.asked(0n, c, b, st, tot0, cf, t16, spec, cs, p3, [], p3)) == True{} : Bool}, L, e)
    case 1n+(+m):
      {==}

def ISG(+spec: Bool, +p: U32, +p2: U32, -xs: List<&1, C.Sx>, +fd: Pl.Found, +spec2: Bool, +p3: U32, -t: C.Rt, s: Pl.Step, -c: C.Cb, +cf: Rn.Cf, +t16: Nat, +tot0: U32)
    -> {isin(Rn.go(Rn.Bt{spec, p, p2, xs, fd, spec2, p3, t}, s, c, cf, t16, tot0)) == True{} : Bool}:
  match s:
    case Pl.Step{+bt, +st}:
      +cs = Rn.cs_of(t16, bt)
      +NR = Rn.nreg(Rn.cf_size(cf), cs, Rn.cf_k(cf))
      ISA(NR, c, Rn.Bt{spec, p, p2, xs, fd, spec2, p3, t}, st, tot0, cf, t16, Pl.Batch.spec(bt) && U32.is_lt(p3, Rn.cf_size(cf)), cs, p3, Nat.sub(NR, 1n), Lb2.PRE(NR, Lb.NR.lo(Rn.cf_size(cf), cs, Rn.cf_k(cf))))

def TAGF(-c: C.Cb, +spec: Bool, +p: U32, +p2: U32, -xs: List<&1, C.Sx>, +fd: Pl.Found, +spec2: Bool, +p3: U32, -t: C.Rt, +l: Rn.Lp, +cf: Rn.Cf, +t16: Nat)
    -> {isin(Rn.turn(False{}, c, Rn.Bt{spec, p, p2, xs, fd, spec2, p3, t}, l, cf, t16)) == True{} : Bool}:
  match l:
    case Rn.Lp{+st, +sn, +tot}:
      ISG(spec, p, p2, xs, fd, spec2, p3, t, Pl.plan(t16, st, sn, fd), c, cf, t16, tot)

# Exported: run.bend's next at a batch's end (rest []) with the next batch
# below the input's end asks a read
def TAGT(-c: C.Cb, +spec: Bool, +p: U32, +p2: U32, -xs: List<&1, C.Sx>, +fd: Pl.Found, +spec2: Bool, +p3: U32, -t: C.Rt, +l: Rn.Lp, +cf: Rn.Cf, +t16: Nat,
    +hn: {U32.is_le(Rn.cf_size(cf), p) == False{} : Bool}) -> {isin(Rn.next(Rn.Pz{c, [], Rn.Bt{spec, p, p2, xs, fd, spec2, p3, t}, l, cf, t16})) == True{} : Bool}:
  (%Equal.sym(Bool, U32.is_le(Rn.cf_size(cf), p), False{}, hn) : {isin(Rn.turn(_, c, Rn.Bt{spec, p, p2, xs, fd, spec2, p3, t}, l, cf, t16)) == True{} : Bool}; TAGF(c, spec, p, p2, xs, fd, spec2, p3, t, l, cf, t16))

def main() -> Unit:
  Unit{}
