# A batch's end (PAR-PLAN.md 12, xpb 58's task 1): run.bend's last read of
# a batch with the chain running (QD) and its batch done (rest []): run_b
# runs the chain through the next batch (lrz2's ENDZ and NXBd, lvn's NXV,
# B chosen anew), the pieces are emptied (lrz's EMPW) and QD holds again
# one batch on (DECB, the batch read as TBF). No law.
import Base
import ../../../deflate/proof/spec.bend as S
import ../../../deflate/proof/reader.bend as Rd
import ../../../gzip-frame/reader.bend as Rr
import ../../../gzip-frame/proof/gs4.bend as R4
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/nat.bend as Nt
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/packed.bend as Pk
import ../../plan.bend as Pl
import ../chain.bend as C
import ../run.bend as Rn
import ./lround.bend as Lr
import ./lplace.bend as Lp
import ./lcw2.bend as Lcw2
import ./lrg.bend as Lrg
import ./lcr2.bend as Lcr2
import ./lrd.bend as Lrd
import ./lvw2.bend as Lw2
import ./lvw3.bend as Lw3
import ./lvw4.bend as Lw4
import ./lvn.bend as Lvn
import ./lemp.bend as Lemp
import ./lrq.bend as Lrq
import ./lbt.bend as Lb
import ./lswp2.bend as Lsw2
import ./lcw1.bend as Lcw1
import ./lce.bend as Lce
import ./lbnd.bend as Lbnd
import ./ld0.bend as Ld0
import ./lrz.bend as Lrz
import ./lrz2.bend as Lrz2

# Small facts
# -----------

# Exported: CRI with nothing left (no SOn, no views) holds at any B: its VR
# is RE
def CRIB(+w: Lcw2.Cw, +j: Bool, +d: Nat, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +P: Nat, +v: Nat, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat, +K: R4.Km, +z: List<&2, U32>, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +ml: Nat, +e0: Nat, +Pv: Nat, +Q6: Nat, +e32: Nat, +B: Nat, +B2: Nat, +Tq: Lcr2.Vq,
    +cri: Lcr2.CRI(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, False{}, []}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq))
    -> Lcr2.CRI(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, False{}, []}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B2, Tq):
  match cri:
    case (+hy, +c1):
      match c1:
        case (+cw, +c2):
          match c2:
            case (+sk, +c3):
              match c3:
                case (+nf, +c4):
                  match c4:
                    case (+dn, +vr):
                      (hy, (cw, (sk, (nf, (dn, Lcr2.RE{{==}, Lce.VRE(z, e, lim, Q, ml, e0, Pv, Q6, e32, Lcr2.obn(out, Wb, Q), B, False{}, I, N, eof, base, stop, [], Tq, vr, {==})})))))

# Exported: a positive n is a successor
def PRE(+n: Nat, +h: {Nat.is_lt(0n, n) == True{} : Bool}) -> Sigma<&2, &2, Nat, cp => {n == 1n+cp : Nat}>:
  match n:
    case 0n:
      Nt.clash.ft(Sigma<&2, &2, Nat, cp => {0n == 1n+cp : Nat}>, h)
    case 1n+(+c):
      (c, {==})

# Exported: a list of length R > 0 is a Con
def KYH(+l: List<&2, U32>, +R: Nat, +hl: {List.length(&2, U32, l) == R : Nat}, +h0: {Nat.is_lt(0n, R) == True{} : Bool})
    -> Sigma<&2, &2, U32, k0 => Sigma<&2, &2, List<&2, U32>, t0 => Sigma<&2, &2, {l == Con{k0, t0} : List<&2, U32>}, _ => {1n+List.length(&2, U32, t0) == R : Nat}>>>:
  match l:
    case Nil{}:
      Nt.clash.ft(Sigma<&2, &2, U32, k0 => Sigma<&2, &2, List<&2, U32>, t0 => Sigma<&2, &2, {[] == Con{k0, t0} : List<&2, U32>}, _ => {1n+List.length(&2, U32, t0) == R : Nat}>>>,
        (%Equal.sym(Nat, 0n, R, hl) : {Nat.is_lt(0n, _) == True{} : Bool}; h0))
    case Con{+k0, +t0}:
      (k0, (t0, ({==}, hl)))

# Exported: a batch from p below the input's end, nreg regions of cs bytes,
# ends below 2^32 (8 |z| < 2^32, cs <= 2^20)
def HW(+z: List<&2, U32>, +size: U32, +bp: U32, +cs: U32, +k: U32, +e32: Nat, +h32e: {e32 == 32n : Nat}, +hsz: {U32.to_nat(size) == Pk.lenn(z) : Nat},
    +hz: {Nat.is_lt(Rd.e8(Pk.lenn(z)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}, +hP: {Nat.is_lt(U32.to_nat(bp), U32.to_nat(size)) == True{} : Bool}, +cr: Lw4.CR<cs>,
    +pc: Sigma<&2, &2, Nat, cp => {U32.to_nat(cs) == 1n+cp : Nat}>)
    -> {Nat.is_lt(Nat.add(U32.to_nat(bp), Nat.mul(Rn.nreg(size, cs, k), U32.to_nat(cs))), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}:
  match cr:
    case Lw4.CR{+f0, +f1, +f2, +f3, +f4, +f5, +f6}:
      match pc:
        case (+cp, +hc):
          +Sz = U32.to_nat(size)
          +C0 = U32.to_nat(cs)
          +X = Nat.mul(Rn.nreg(size, cs, k), C0)
          +Y = Nat.add(U32.to_nat(bp), X)
          +hS = Nt.lt.rw(Sz, Pk.lenn(z), Arr.AR.P2(29n), hsz, Lw4.Z29(Pk.lenn(z), e32, h32e, hz))
          +hc29 = Nt.le.lt(C0, Arr.AR.P2(20n), Arr.AR.P2(29n), Nt.lt.le1(C0, Arr.AR.P2(20n), Lw4.to20(cs, f5)), Arr.AR.p2.lt(20n, 29n, {==}))
          +h1 = Lw4.DBL(Nat.add(Sz, C0), 29n, Nt.addlt(Sz, C0, Arr.AR.P2(29n), Nt.lt.le1(Sz, Arr.AR.P2(29n), hS), hc29))
          +hS30 = Nt.le.lt(Sz, Arr.AR.P2(29n), Arr.AR.P2(30n), Nt.lt.le1(Sz, Arr.AR.P2(29n), hS), Arr.AR.p2.lt(29n, 30n, {==}))
          +h2 = Lw4.DBL(Nat.add(Sz, Nat.add(Sz, C0)), 30n, Nt.addlt(Sz, Nat.add(Sz, C0), Arr.AR.P2(30n), Nt.lt.le1(Sz, Arr.AR.P2(30n), hS30), h1))
          +h3 = Nt.lt.add2(U32.to_nat(bp), Sz, X, Nat.add(Sz, C0), hP, Lb.NR.c(size, cs, k, cp, hc))
          +h4 = Nt.lt.le(Nat.add(Sz, Nat.add(Sz, C0)), Y, Arr.AR.P2(31n), h3, Nt.lt.le1(Nat.add(Sz, Nat.add(Sz, C0)), Arr.AR.P2(31n), h2))
          +hk = Equal.trans(Bool, Nat.is_lt(31n, e32), Nat.is_lt(31n, 32n), True{}, Equal.cong(Nat, Bool, u => Nat.is_lt(31n, u), e32, 32n, h32e), {==})
          Lw4.TOUP(Y, e32, Nt.lt.le(Arr.AR.P2(31n), Y, Arr.AR.P2(e32), h4, Nt.lt.le1(Arr.AR.P2(31n), Arr.AR.P2(e32), Arr.AR.p2.lt(31n, e32, hk))))

# Exported: NV as a Sigma (a function giving NV is then Data)
def NVS(+size: U32, +look: U32, +p: U32, +T: Lcr2.Vq) -> Data:
  Sigma<&2, &2, Lvn.NV<T, size, look, p>, _ => Unit>

# lvn's NXV with NVS
def NVW(+z: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +ob: Nat, +B: Nat, +I: Nat, +N: Nat, +eof: Bool, +base: U32, +stop: U32, +k: U32, +t: List<&2, U32>, +spec: Bool, +size: U32, +look: U32, +cs: U32, +p4: U32,
    +r: Sigma<&2, &2, Lcr2.Vq, T1 => Sigma<&2, &2, Lcr2.VR<z, e, lim, S.p2(15n), 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, ob, B, False{}, I, N, eof, base, stop, Lw2.bvs(Con{k, t}, spec, size, look, cs, p4, 17n), T1>, _ => Lvn.NV<T1, size, look, Lvn.pk(t, cs, p4)>>>)
    -> Sigma<&2, &2, Lcr2.Vq, T1 => Sigma<&2, &2, Lcr2.VR<z, e, lim, S.p2(15n), 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, ob, B, False{}, I, N, eof, base, stop, Lw2.bvs(Con{k, t}, spec, size, look, cs, p4, 17n), T1>, _ => NVS(size, look, Lvn.pk(t, cs, p4), T1)>>:
  match r:
    case (+T1, +r1):
      match r1:
        case (+vr, +nv):
          (T1, (vr, (nv, Unit{})))

# The batch's end
# ---------------

# the answer once the pieces are emptied: w3 taken apart, the regions found
# (nf) are the next batch's
def BEX(+w3: Lcw2.Cw, +j3: Bool, +d3: Nat, +I3: Nat, +N3: Nat, +n3: U32, +eof3: Bool, +P3: Nat, +v3: Nat, +base3: U32, +stop3: U32, +G3: List<&2, U32>, +m3: Nat, +son3: Bool, +vds3: List<&2, Lrg.Vd>, nf: List<&1, C.Sx> & Pl.Found, +cf: Rn.Cf, +t16: Nat, +st: Pl.PSt, +bspec: Bool, +bp: U32, +bp2: U32, +tot0: U32, +bspec2: Bool, +bp3: U32, +spec3: Bool, +p4: U32, t3: C.Rt,
    +Wt2: List<&2, U32>, +Wt: List<&2, U32>, +J: List<&2, U32>, +B: Nat, +T1: Lcr2.Vq, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +gf: Lrz.GF(cf, z),
    +cri: Lcr2.CRI(Lcr2.Cz{Lemp.w0(w3), j3, d3, I3, N3, n3, eof3, P3, v3, base3, stop3, G3, m3, son3, vds3}, K, z, e, lim, S.p2(15n), List.append(&2, U32, Lk.rev_onto(J, []), out), Lk.lapp(Wt2, J), 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, B, T1),
    +ou: Lr.OU(Lp.ocd(Lemp.wl(w3)), Wt2, Wt), +hB0: {Nat.is_lt(0n, B) == True{} : Bool}, +nv: Lvn.NV<T1, Rn.cf_size(cf), Rn.cf_look(cf), bp2>,
    +xb: Lrz.XBF<Lw3.fsl(nf), z, bspec2, Rn.cf_size(cf), Rn.cf_look(cf), Rn.cf_k(cf), bp2, bp3>, +tb: Lrz.TBF<t3, z, spec3, Rn.cf_size(cf), Rn.cf_look(cf), Rn.cf_k(cf), bp3, p4>)
    -> Lrz.NXI(Rn.nx_tot(Rn.total(C.Cb{Lcw2.chw(w3, d3, z, I3, N3, n3, e), base3}), nf, Lcr2.rst(son3, stop3, Lrg.vsxs(z, vds3, 16384n, 17n)), cf, t16, st, bspec, bp, bp2, tot0, bspec2, bp3, spec3, p4, t3), Wt, z, K, out, e, lim, e32):
  match w3:
    case Lcw2.WI{+cs}:
      match cs:
        case Lsw2.Cs{+x, +pp, +ll, +crc, +cnt, +total, +from, +em, +eofr, +s}:
          match nf:
            case (xs2, fd2):
              (ll, ({==}, (Wt2, (ou, (gf, Lrz.QD{Lemp.w0(Lcw2.WI{Lsw2.Cs{x, pp, ll, crc, cnt, total, from, em, eofr, s}}), j3, d3, I3, N3, n3, eof3, P3, v3, base3, stop3, G3, m3, son3, vds3, J, B, T1, {==}, {==}, cri, hB0, nv, xb, tb})))))
    case Lcw2.WJ{+cj}:
      match cj:
        case Lcw1.Cj{+x, +pp, +ll, +y, +crc, +cnt, +total, +from, +em, +eofr}:
          match nf:
            case (xs2, fd2):
              (ll, ({==}, (Wt2, (ou, (gf, Lrz.QD{Lemp.w0(Lcw2.WJ{Lcw1.Cj{x, pp, ll, y, crc, cnt, total, from, em, eofr}}), j3, d3, I3, N3, n3, eof3, P3, v3, base3, stop3, G3, m3, son3, vds3, J, B, T1, {==}, {==}, cri, hB0, nv, xb, tb})))))

# lrz's EMR taken apart
def BEW(+w3: Lcw2.Cw, +j3: Bool, +d3: Nat, +I3: Nat, +N3: Nat, +n3: U32, +eof3: Bool, +P3: Nat, +v3: Nat, +base3: U32, +stop3: U32, +G3: List<&2, U32>, +m3: Nat, +son3: Bool, +vds3: List<&2, Lrg.Vd>, nf: List<&1, C.Sx> & Pl.Found, +cf: Rn.Cf, +t16: Nat, +st: Pl.PSt, +bspec: Bool, +bp: U32, +bp2: U32, +tot0: U32, +bspec2: Bool, +bp3: U32, +spec3: Bool, +p4: U32, t3: C.Rt,
    +Wt: List<&2, U32>, +J: List<&2, U32>, +B: Nat, +T1: Lcr2.Vq, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +gf: Lrz.GF(cf, z), +r: Lrz.EMR(w3, j3, d3, I3, N3, n3, eof3, P3, v3, base3, stop3, G3, m3, son3, vds3, Wt, J, z, K, out, e, lim, e32, B, T1), +hB0: {Nat.is_lt(0n, B) == True{} : Bool}, +nv: Lvn.NV<T1, Rn.cf_size(cf), Rn.cf_look(cf), bp2>,
    +xb: Lrz.XBF<Lw3.fsl(nf), z, bspec2, Rn.cf_size(cf), Rn.cf_look(cf), Rn.cf_k(cf), bp2, bp3>, +tb: Lrz.TBF<t3, z, spec3, Rn.cf_size(cf), Rn.cf_look(cf), Rn.cf_k(cf), bp3, p4>)
    -> Lrz.NXI(Rn.nx_tot(Rn.total(C.Cb{Lcw2.chw(w3, d3, z, I3, N3, n3, e), base3}), nf, Lcr2.rst(son3, stop3, Lrg.vsxs(z, vds3, 16384n, 17n)), cf, t16, st, bspec, bp, bp2, tot0, bspec2, bp3, spec3, p4, t3), Wt, z, K, out, e, lim, e32):
  match r:
    case (+Wt2, +r1):
      match r1:
        case (+ou2, +cri2):
          BEX(w3, j3, d3, I3, N3, n3, eof3, P3, v3, base3, stop3, G3, m3, son3, vds3, nf, cf, t16, st, bspec, bp, bp2, tot0, bspec2, bp3, spec3, p4, t3, Wt2, Wt, J, B, T1, z, K, out, e, lim, e32, gf, cri2, ou2, hB0, nv, xb, tb)

# NXBd's answer: the chain's rounds through the next batch, then BEW
def FED0R(-c: C.Cb, +bspec: Bool, +bp: U32, +bp2: U32, xs: List<&1, C.Sx>, fd: Pl.Found, +bspec2: Bool, +bp3: U32, t: C.Rt, +st: Pl.PSt, +tot0: U32, +cf: Rn.Cf, +t16: Nat, +spec3: Bool, +p4: U32, t3: C.Rt, +Wt: List<&2, U32>, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +hlim: {lim == Rn.lim() : U32}, +he: {e == Rn.depth() : Nat},
    +w: Lcw2.Cw, +j: Bool, +d: Nat, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +P: Nat, +v: Nat, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat, +Jall: List<&2, U32>, +B2: Nat, +hB2: {Nat.is_lt(0n, B2) == True{} : Bool}, +k0: U32, +t0: List<&2, U32>, +csx: U32,
    +ec: {c == C.Cb{Lcw2.chw(w, d, z, I, N, n, e), base} : C.Cb}, +hxs: {xs == Lrg.vsxs(z, Lw2.bvs(Con{k0, t0}, bspec, Rn.cf_size(cf), Rn.cf_look(cf), csx, bp, 17n), 16384n, C.E0()) : List<&1, C.Sx>},
    +gf: Lrz.GF(cf, z), +tb: Lrz.TBF<t, z, bspec2, Rn.cf_size(cf), Rn.cf_look(cf), Rn.cf_k(cf), bp2, bp3>, +tb3: Lrz.TBF<t3, z, spec3, Rn.cf_size(cf), Rn.cf_look(cf), Rn.cf_k(cf), bp3, p4>, +hpk: {Lvn.pk(t0, csx, bp) == bp2 : U32},
    rr: Lrz2.NXOd(U32.to_nat(256), k0, t0, w, j, d, I, N, n, eof, P, v, base, stop, G, m, K, z, bspec, Rn.cf_size(cf), Rn.cf_look(cf), csx, e, lim, List.append(&2, U32, Lk.rev_onto(Jall, []), out), Lk.lapp(Wt, Jall), e32, B2, Rn.fuel_of(cf), bp, T1 => NVS(Rn.cf_size(cf), Rn.cf_look(cf), Lvn.pk(t0, csx, bp), T1)))
    -> Lrz.NXI(Rn.run_b(Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, c, st, tot0, cf, t16, spec3, p4, t3), Wt, z, K, out, e, lim, e32):
  match rr:
    case (+T1, +r1):
      match r1:
        case (+nvs, +r2):
          match nvs:
            case (+nv1, +u1):
              match r2:
                case (+eqC, +ro):
                  match ro:
                    case Lrd.RD{+J2, +cz3, +h3, +eq3, +cri3, +le3, +st3}:
                      match cz3:
                        case Lcr2.Cz{+w3, +j3, +d3, +I3, +N3, +n3, +eof3, +P3, +v3, +base3, +stop3, +G3, +m3, +son3, +vds3}:
                          +F = Rn.fuel_of(cf)
                          +R = U32.to_nat(256)
                          +Et = Equal.trans(C.Cr, Rn.run(xs, c, F), C.chain(R, F, Lcr2.rst(False{}, stop, Lrg.vsxs(z, Lw2.bvs(Con{k0, t0}, bspec, Rn.cf_size(cf), Rn.cf_look(cf), csx, bp, 17n), 16384n, 17n)), C.Cb{Lcw2.chw(w, d, z, I, N, n, e), base}, lim, e), Lcr2.crz(Lcr2.Cz{w3, j3, d3, I3, N3, n3, eof3, P3, v3, base3, stop3, G3, m3, son3, vds3}, z, e, 16384n, 17n, h3), Lrz.EQRUN(F, xs, c, Lcr2.rst(False{}, stop, Lrg.vsxs(z, Lw2.bvs(Con{k0, t0}, bspec, Rn.cf_size(cf), Rn.cf_look(cf), csx, bp, 17n), 16384n, 17n)), C.Cb{Lcw2.chw(w, d, z, I, N, n, e), base}, lim, e, hxs, ec, hlim, he),
                            Equal.trans(C.Cr, C.chain(R, F, Lcr2.rst(False{}, stop, Lrg.vsxs(z, Lw2.bvs(Con{k0, t0}, bspec, Rn.cf_size(cf), Rn.cf_look(cf), csx, bp, 17n), 16384n, 17n)), C.Cb{Lcw2.chw(w, d, z, I, N, n, e), base}, lim, e), C.ch_rounds(R, Lcr2.crz(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, False{}, Lw2.bvs(Con{k0, t0}, bspec, Rn.cf_size(cf), Rn.cf_look(cf), csx, bp, 17n)}, z, e, 16384n, 17n, False{}), F, lim, e), Lcr2.crz(Lcr2.Cz{w3, j3, d3, I3, N3, n3, eof3, P3, v3, base3, stop3, G3, m3, son3, vds3}, z, e, 16384n, 17n, h3), eqC, eq3))
                          (%Equal.sym(C.Cr, Rn.run(xs, c, F), Lcr2.crz(Lcr2.Cz{w3, j3, d3, I3, N3, n3, eof3, P3, v3, base3, stop3, G3, m3, son3, vds3}, z, e, 16384n, 17n, h3), Et) : Lrz.NXI(Rn.nx_both((_, C.specs(t, 16384n, C.E0())), cf, t16, st, bspec, bp, bp2, tot0, bspec2, bp3, spec3, p4, t3), Wt, z, K, out, e, lim, e32);
                            BEW(w3, j3, d3, I3, N3, n3, eof3, P3, v3, base3, stop3, G3, m3, son3, vds3, Rn.found(C.st_list(C.specs(t, 16384n, C.E0()), []), 0n, 0n, []), cf, t16, st, bspec, bp, bp2, tot0, bspec2, bp3, spec3, p4, t3, Wt, Lk.lapp(Jall, J2), B2, T1, z, K, out, e, lim, e32, gf,
                              Lrz.EMPW(w3, j3, d3, I3, N3, n3, eof3, P3, v3, base3, stop3, G3, m3, son3, vds3, Wt, Lk.lapp(Jall, J2), z, K, out, e, lim, e32, B2, T1, Lrz.NRM(Lcr2.Cz{w3, j3, d3, I3, N3, n3, eof3, P3, v3, base3, stop3, G3, m3, son3, vds3}, Jall, J2, Wt, z, K, out, e, lim, e32, B2, T1, cri3)),
                              hB2, (%hpk : Lvn.NV<T1, Rn.cf_size(cf), Rn.cf_look(cf), _>; nv1), Lrz.DECB(t, z, bspec2, Rn.cf_size(cf), Rn.cf_look(cf), Rn.cf_k(cf), bp2, bp3, tb), tb3))

# the batch's first key and the rest (lvw2's kys a Con): ENDZ, B anew, NXBd
def FED0K(-c: C.Cb, +bspec: Bool, +bp: U32, +bp2: U32, xs: List<&1, C.Sx>, fd: Pl.Found, +bspec2: Bool, +bp3: U32, t: C.Rt, +st: Pl.PSt, +tot0: U32, +cf: Rn.Cf, +t16: Nat, +spec3: Bool, +p4: U32, t3: C.Rt, +Wt: List<&2, U32>, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +hk: {R4.isok(K) == True{} : Bool}, +e15: Nat, +h15: {e15 == 15n : Nat}, +hQ: {S.p2(e15) == S.p2(15n) : Nat}, +pq: U32, +hp: {U32.to_nat(pq) == S.p2(15n) : Nat}, +hp32: {pq == 32768 : U32}, +h32e: {e32 == 32n : Nat}, +he: {e == Rn.depth() : Nat}, +hlim: {lim == Rn.lim() : U32},
    +hz: {Nat.is_lt(Rd.e8(Pk.lenn(z)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}, +hlk: {Nat.is_lt(1027n, 1n+U32.to_nat(Rn.cf_look(cf))) == True{} : Bool}, +Pc: Nat, +vv: Nat, +cfx: Lr.CF(Pc, e, lim, S.p2(15n)),
    +hv: {Nat.is_lt(2n+vv, 32n) == True{} : Bool}, +hzv: {Nat.is_lt(Pk.lenn(z), Arr.AR.P2(vv)) == True{} : Bool}, +hLL: {U32.is_lt(lim, C.pl_lim(17n)) == False{} : Bool},
    +w: Lcw2.Cw, +j: Bool, +d: Nat, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +P: Nat, +v: Nat, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat, +son: Bool, +vds: List<&2, Lrg.Vd>, +Jall: List<&2, U32>, +B: Nat, +Tq: Lcr2.Vq,
    +ec: {c == C.Cb{Lcw2.chw(w, d, z, I, N, n, e), base} : C.Cb}, +er: {[] == Lcr2.rst(son, stop, Lrg.vsxs(z, vds, 16384n, 17n)) : List<&1, C.Sx>},
    +cri: Lcr2.CRI(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, K, z, e, lim, S.p2(15n), List.append(&2, U32, Lk.rev_onto(Jall, []), out), Lk.lapp(Wt, Jall), 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, B, Tq), +nv: Lvn.NV<Tq, Rn.cf_size(cf), Rn.cf_look(cf), bp>, +gf: Lrz.GF(cf, z), +tb: Lrz.TBF<t, z, bspec2, Rn.cf_size(cf), Rn.cf_look(cf), Rn.cf_k(cf), bp2, bp3>, +tb3: Lrz.TBF<t3, z, spec3, Rn.cf_size(cf), Rn.cf_look(cf), Rn.cf_k(cf), bp3, p4>,
    +hl: {Rn.cf_look(cf) == 130048 : U32}, +hsz: {U32.to_nat(Rn.cf_size(cf)) == Pk.lenn(z) : Nat},
    +csx: U32, +crx: Lw4.CR<csx>, +l: List<&2, U32>, +hx: {xs == Lrg.vsxs(z, Lw2.bvs(l, bspec, Rn.cf_size(cf), Rn.cf_look(cf), csx, bp, 17n), 16384n, C.E0()) : List<&1, C.Sx>}, +he2: {bp2 == Lrq.bnd(Rn.nreg(Rn.cf_size(cf), csx, Rn.cf_k(cf)), csx, bp) : U32},
    +hwN: {Nat.is_lt(Nat.add(U32.to_nat(bp), Nat.mul(Rn.nreg(Rn.cf_size(cf), csx, Rn.cf_k(cf)), U32.to_nat(csx))), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    +ky: Sigma<&2, &2, U32, k0 => Sigma<&2, &2, List<&2, U32>, t0 => Sigma<&2, &2, {l == Con{k0, t0} : List<&2, U32>}, _ => {1n+List.length(&2, U32, t0) == Rn.nreg(Rn.cf_size(cf), csx, Rn.cf_k(cf)) : Nat}>>>)
    -> Lrz.NXI(Rn.run_b(Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, c, st, tot0, cf, t16, spec3, p4, t3), Wt, z, K, out, e, lim, e32):
  match ky:
    case (+k0, +ky1):
      match ky1:
        case (+t0, +ky2):
          match ky2:
            case (+ekys, +hlen):
              +O1 = List.append(&2, U32, Lk.rev_onto(Jall, []), out)
              +W1 = Lk.lapp(Wt, Jall)
              +ob = Lcr2.obn(O1, W1, S.p2(15n))
              +X = Nat.add(U32.to_nat((csx + Rn.cf_look(cf) : U32)), Nat.add(4n, ob))
              +NR = Rn.nreg(Rn.cf_size(cf), csx, Rn.cf_k(cf))
              +hxs = Equal.trans(List<&1, C.Sx>, xs, Lrg.vsxs(z, Lw2.bvs(l, bspec, Rn.cf_size(cf), Rn.cf_look(cf), csx, bp, 17n), 16384n, C.E0()), Lrg.vsxs(z, Lw2.bvs(Con{k0, t0}, bspec, Rn.cf_size(cf), Rn.cf_look(cf), csx, bp, 17n), 16384n, C.E0()), hx,
                Equal.cong(List<&2, U32>, List<&1, C.Sx>, q => Lrg.vsxs(z, Lw2.bvs(q, bspec, Rn.cf_size(cf), Rn.cf_look(cf), csx, bp, 17n), 16384n, C.E0()), l, Con{k0, t0}, ekys))
              +hpk = Equal.trans(U32, Lvn.pk(t0, csx, bp), Lrq.bnd(1n+List.length(&2, U32, t0), csx, bp), bp2, Lbnd.PKB(t0, csx, bp),
                Equal.trans(U32, Lrq.bnd(1n+List.length(&2, U32, t0), csx, bp), Lrq.bnd(NR, csx, bp), bp2, Equal.cong(Nat, U32, q => Lrq.bnd(q, csx, bp), 1n+List.length(&2, U32, t0), NR, hlen), Equal.sym(U32, bp2, Lrq.bnd(NR, csx, bp), he2)))
              +criB = CRIB(w, j, d, I, N, n, eof, P, v, base, stop, G, m, K, z, e, lim, S.p2(15n), O1, W1, 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, B, 1n+X, Tq,
                Lrz2.ENDZ(w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds, K, z, e, lim, S.p2(15n), O1, W1, 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, B, Tq, Equal.sym(List<&1, C.Sx>, [], Lcr2.rst(son, stop, Lrg.vsxs(z, vds, 16384n, 17n)), er), cri))
              FED0R(c, bspec, bp, bp2, xs, fd, bspec2, bp3, t, st, tot0, cf, t16, spec3, p4, t3, Wt, z, K, out, e, lim, e32, hlim, he, w, j, d, I, N, n, eof, P, v, base, stop, G, m, Jall, 1n+X, {==}, k0, t0, csx, ec, hxs, gf, tb, tb3, hpk,
                Lrz2.NXBd(U32.to_nat(256), k0, t0, w, j, d, I, N, n, eof, P, v, base, stop, G, m, K, z, bspec, Rn.cf_size(cf), Rn.cf_look(cf), csx, e, lim, O1, W1, e32, h32e, 1n+X, Tq, Rn.fuel_of(cf), bp, hk, {==}, e15, h15, hQ, pq, hp, hp32, T1 => NVS(Rn.cf_size(cf), Rn.cf_look(cf), Lvn.pk(t0, csx, bp), T1), criB,
                  ev => NVW(z, e, lim, e32, ob, 1n+X, I, N, eof, base, stop, k0, t0, bspec, Rn.cf_size(cf), Rn.cf_look(cf), csx, bp, Lvn.NXV(k0, t0, z, bspec, Rn.cf_size(cf), Rn.cf_look(cf), hl, csx, e, lim, Pc, vv, e32, h32e, ob, 1n+X, I, N, eof, base, stop, Tq, bp, ev, nv, crx, hsz, hz, hlk, Nt.lt.self(X), cfx, hv, hzv, hLL,
                    (%Equal.sym(Nat, 1n+List.length(&2, U32, t0), NR, hlen) : {Nat.is_lt(Nat.add(U32.to_nat(bp), Nat.mul(_, U32.to_nat(csx))), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}; hwN)))))

# Exported: a batch's last read with the chain running (QD) and its batch
# done: run_b's answer is QD one batch on (xb the batch the chain goes
# through, tb the one read, tb3 the one just read; hP the batch starts below
# the input's end)
def FED0D(-c: C.Cb, +bspec: Bool, +bp: U32, +bp2: U32, xs: List<&1, C.Sx>, fd: Pl.Found, +bspec2: Bool, +bp3: U32, t: C.Rt, +st: Pl.PSt, +tot0: U32, +cf: Rn.Cf, +t16: Nat, +spec3: Bool, +p4: U32, t3: C.Rt, +Wt: List<&2, U32>, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +hk: {R4.isok(K) == True{} : Bool}, +e15: Nat, +h15: {e15 == 15n : Nat}, +hQ: {S.p2(e15) == S.p2(15n) : Nat}, +pq: U32, +hp: {U32.to_nat(pq) == S.p2(15n) : Nat}, +hp32: {pq == 32768 : U32}, +h32e: {e32 == 32n : Nat}, +he: {e == Rn.depth() : Nat}, +hlim: {lim == Rn.lim() : U32},
    +hz: {Nat.is_lt(Rd.e8(Pk.lenn(z)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}, +hlk: {Nat.is_lt(1027n, 1n+U32.to_nat(Rn.cf_look(cf))) == True{} : Bool}, +Pc: Nat, +vv: Nat, +cfx: Lr.CF(Pc, e, lim, S.p2(15n)),
    +hv: {Nat.is_lt(2n+vv, 32n) == True{} : Bool}, +hzv: {Nat.is_lt(Pk.lenn(z), Arr.AR.P2(vv)) == True{} : Bool}, +hLL: {U32.is_lt(lim, C.pl_lim(17n)) == False{} : Bool},
    +hP: {Nat.is_lt(U32.to_nat(bp), U32.to_nat(Rn.cf_size(cf))) == True{} : Bool},
    +w: Lcw2.Cw, +j: Bool, +d: Nat, +I: Nat, +N: Nat, +n: U32, +eof: Bool, +P: Nat, +v: Nat, +base: U32, +stop: U32, +G: List<&2, U32>, +m: Nat, +son: Bool, +vds: List<&2, Lrg.Vd>, +Jall: List<&2, U32>, +B: Nat, +Tq: Lcr2.Vq,
    +ec: {c == C.Cb{Lcw2.chw(w, d, z, I, N, n, e), base} : C.Cb}, +er: {[] == Lcr2.rst(son, stop, Lrg.vsxs(z, vds, 16384n, 17n)) : List<&1, C.Sx>},
    +cri: Lcr2.CRI(Lcr2.Cz{w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds}, K, z, e, lim, S.p2(15n), List.append(&2, U32, Lk.rev_onto(Jall, []), out), Lk.lapp(Wt, Jall), 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, B, Tq), +nv: Lvn.NV<Tq, Rn.cf_size(cf), Rn.cf_look(cf), bp>, +gf: Lrz.GF(cf, z), +xb: Lrz.XBF<xs, z, bspec, Rn.cf_size(cf), Rn.cf_look(cf), Rn.cf_k(cf), bp, bp2>, +tb: Lrz.TBF<t, z, bspec2, Rn.cf_size(cf), Rn.cf_look(cf), Rn.cf_k(cf), bp2, bp3>, +tb3: Lrz.TBF<t3, z, spec3, Rn.cf_size(cf), Rn.cf_look(cf), Rn.cf_k(cf), bp3, p4>)
    -> Lrz.NXI(Rn.run_b(Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, c, st, tot0, cf, t16, spec3, p4, t3), Wt, z, K, out, e, lim, e32):
  match gf:
    case (+hl, +g1):
      match g1:
        case (+hsz, +h0s):
          match xb:
            case Lrz.XF{+csx, +crx, +hx, +he2}:
              +NR = Rn.nreg(Rn.cf_size(cf), csx, Rn.cf_k(cf))
              +l = Lw2.kys(NR, z, bspec, Rn.cf_size(cf), Rn.cf_look(cf), csx, bp, 17n)
              FED0K(c, bspec, bp, bp2, xs, fd, bspec2, bp3, t, st, tot0, cf, t16, spec3, p4, t3, Wt, z, K, out, e, lim, e32, hk, e15, h15, hQ, pq, hp, hp32, h32e, he, hlim, hz, hlk, Pc, vv, cfx, hv, hzv, hLL, w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds, Jall, B, Tq, ec, er, cri, nv, (hl, (hsz, h0s)), tb, tb3, hl, hsz, csx, crx, l, hx, he2,
                HW(z, Rn.cf_size(cf), bp, csx, Rn.cf_k(cf), e32, h32e, hsz, hz, hP, crx, PRE(U32.to_nat(csx), Lw4.HC0(csx, crx))),
                KYH(l, NR, Lw2.KYL(NR, z, bspec, Rn.cf_size(cf), Rn.cf_look(cf), csx, bp, 17n), Lb.NR.lo(Rn.cf_size(cf), csx, Rn.cf_k(cf))))


# The batch's reads
# -----------------

# Exported: reads asked (n >= 1): the invariant carries over (rest [])
def ASKI(n: Nat, +h0: {Nat.is_lt(0n, n) == True{} : Bool}, -c: C.Cb, +bspec: Bool, +bp: U32, +bp2: U32, -xs: List<&1, C.Sx>, +fd: Pl.Found, +bspec2: Bool, +bp3: U32, -t: C.Rt, +st: Pl.PSt, +tot0: U32, +cf: Rn.Cf, +t16: Nat, +spec: Bool, +cs: U32, +Wt: List<&2, U32>, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat,
    +hz: Sigma<&2, &2, Lrz.GF(cf, z), _ => Lrz.RQ<c, [], xs, t, bspec, bp, bp2, bspec2, bp3, cf, Wt, z, K, out, e, lim, e32>>)
    -> Lrz.SPI(Rn.asked(n, c, Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, st, tot0, cf, t16, spec, cs, bp3, [], bp3), Wt, z, K, out, e, lim, e32):
  match n:
    case 0n:
      Nt.clash.ft(Lrz.SPI(Rn.asked(0n, c, Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, st, tot0, cf, t16, spec, cs, bp3, [], bp3), Wt, z, K, out, e, lim, e32), h0)
    case 1n+(+l):
      hz

# Exported: run.bend's go: nreg >= 1 reads asked
def GOI(+cf: Rn.Cf, +bspec: Bool, +bp: U32, +bp2: U32, -xs: List<&1, C.Sx>, +fd: Pl.Found, +bspec2: Bool, +bp3: U32, -t: C.Rt, s: Pl.Step, -c: C.Cb, +t16: Nat, +tot0: U32, +Wt: List<&2, U32>, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat,
    +hz: Sigma<&2, &2, Lrz.GF(cf, z), _ => Lrz.RQ<c, [], xs, t, bspec, bp, bp2, bspec2, bp3, cf, Wt, z, K, out, e, lim, e32>>)
    -> Lrz.SPI(Rn.go(Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, s, c, cf, t16, tot0), Wt, z, K, out, e, lim, e32):
  match s:
    case Pl.Step{+bt, +st}:
      +cs = Rn.cs_of(t16, bt)
      ASKI(Rn.nreg(Rn.cf_size(cf), cs, Rn.cf_k(cf)), Lb.NR.lo(Rn.cf_size(cf), cs, Rn.cf_k(cf)), c, bspec, bp, bp2, xs, fd, bspec2, bp3, t, st, tot0, cf, t16, Pl.Batch.spec(bt) && U32.is_lt(bp3, Rn.cf_size(cf)), cs, Wt, z, K, out, e, lim, e32, hz)

# Exported: run.bend's turn when the batch starts below the input's end
def TURNI(end: Bool, +hend: {end == False{} : Bool}, -c: C.Cb, +bspec: Bool, +bp: U32, +bp2: U32, -xs: List<&1, C.Sx>, +fd: Pl.Found, +bspec2: Bool, +bp3: U32, -t: C.Rt, l: Rn.Lp, +cf: Rn.Cf, +t16: Nat, +Wt: List<&2, U32>, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat,
    +hz: Sigma<&2, &2, Lrz.GF(cf, z), _ => Lrz.RQ<c, [], xs, t, bspec, bp, bp2, bspec2, bp3, cf, Wt, z, K, out, e, lim, e32>>)
    -> Lrz.SPI(Rn.turn(end, c, Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, l, cf, t16), Wt, z, K, out, e, lim, e32):
  match end:
    case True{}:
      Nt.clash.ft(Lrz.SPI(Rn.turn(True{}, c, Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, l, cf, t16), Wt, z, K, out, e, lim, e32), Equal.sym(Bool, True{}, False{}, hend))
    case False{}:
      match l:
        case Rn.Lp{+st, +sn, +tot}:
          GOI(cf, bspec, bp, bp2, xs, fd, bspec2, bp3, t, Pl.plan(t16, st, sn, fd), c, t16, tot, Wt, z, K, out, e, lim, e32, hz)

# Exported: run.bend's next with the chain's batch done (rest []), the
# batch below the input's end: the reads begin, the invariant carries over
def NEXTNI(-c: C.Cb, +bspec: Bool, +bp: U32, +bp2: U32, -xs: List<&1, C.Sx>, +fd: Pl.Found, +bspec2: Bool, +bp3: U32, -t: C.Rt, l: Rn.Lp, +cf: Rn.Cf, +t16: Nat, +Wt: List<&2, U32>, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat,
    +hn: {U32.is_le(Rn.cf_size(cf), bp) == False{} : Bool}, +hz: Lrz.PZI(Rn.Pz{c, [], Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, l, cf, t16}, Wt, z, K, out, e, lim, e32))
    -> Lrz.SPI(Rn.next(Rn.Pz{c, [], Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, l, cf, t16}), Wt, z, K, out, e, lim, e32):
  TURNI(U32.is_le(Rn.cf_size(cf), bp), hn, c, bspec, bp, bp2, xs, fd, bspec2, bp3, t, l, cf, t16, Wt, z, K, out, e, lim, e32, hz)

# Exported: a read with more left: the invariant carries over
def FED1I(+l2: Nat, -c: C.Cb, +bspec: Bool, +bp: U32, +bp2: U32, -xs: List<&1, C.Sx>, +fd: Pl.Found, +bspec2: Bool, +bp3: U32, -t: C.Rt, +st: Pl.PSt, +tot0: U32, +cf: Rn.Cf, +t16: Nat,
    +spec: Bool, +cs: U32, +q3: U32, -got: List<&1, C.Rg>, +p: U32, -a: Array<U32>, +Wt: List<&2, U32>, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat,
    +hz: Lrz.PWI(Rn.Pw{c, Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, st, tot0, cf, t16, Rn.Rq{spec, cs, q3, got, p, 1n+l2}}, Wt, z, K, out, e, lim, e32))
    -> Lrz.SPI(Rn.asked(1n+l2, c, Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, st, tot0, cf, t16, spec, cs, q3, Con{Rn.region(spec, Rn.cf_size(cf), cs, p, Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p), a), got}, (p + cs : U32)), Wt, z, K, out, e, lim, e32):
  hz

# The first batches (QA, QB)
# --------------------------

# QB one batch on: nf the dummy region's batch decoded
def ZQB(nf: List<&1, C.Sx> & Pl.Found, +cf: Rn.Cf, +t16: Nat, +st: Pl.PSt, +bspec: Bool, +bp: U32, +bp2: U32, +tot0: U32, +bspec2: Bool, +bp3: U32, +spec3: Bool, +p4: U32, t3: C.Rt, +Wt: List<&2, U32>, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat,
    +ew: {Wt == [] : List<&2, U32>}, +gf: Lrz.GF(cf, z), +hx: {Lw3.fsl(nf) == Lrq.dec(Lrq.t0()) : List<&1, C.Sx>}, +h0: {bp2 == 0 : U32}, +h1: {bp3 == 0 : U32},
    +tb: Lrz.TBF<t3, z, spec3, Rn.cf_size(cf), Rn.cf_look(cf), Rn.cf_k(cf), bp3, p4>)
    -> Lrz.NXI(Rn.nx_tot(Rn.total(C.start(Rn.depth())), nf, [], cf, t16, st, bspec, bp, bp2, tot0, bspec2, bp3, spec3, p4, t3), Wt, z, K, out, e, lim, e32):
  match nf:
    case (xs2, fd2):
      ([], ({==}, (Wt, ({==}, (gf, Lrz.QB{{==}, {==}, hx, h0, h1, tb, ew})))))

# QC one batch on: nf the first batch decoded
def ZQC(nf: List<&1, C.Sx> & Pl.Found, +cf: Rn.Cf, +t16: Nat, +st: Pl.PSt, +bspec: Bool, +bp: U32, +bp2: U32, +tot0: U32, +bspec2: Bool, +bp3: U32, +spec3: Bool, +p4: U32, t3: C.Rt, +Wt: List<&2, U32>, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat,
    +ew: {Wt == [] : List<&2, U32>}, +gf: Lrz.GF(cf, z), +h0: {bp2 == 0 : U32},
    +xb: Lrz.XBF<Lw3.fsl(nf), z, bspec2, Rn.cf_size(cf), Rn.cf_look(cf), Rn.cf_k(cf), bp2, bp3>, +tb: Lrz.TBF<t3, z, spec3, Rn.cf_size(cf), Rn.cf_look(cf), Rn.cf_k(cf), bp3, p4>)
    -> Lrz.NXI(Rn.nx_tot(Rn.total(C.start(Rn.depth())), nf, [], cf, t16, st, bspec, bp, bp2, tot0, bspec2, bp3, spec3, p4, t3), Wt, z, K, out, e, lim, e32):
  match nf:
    case (xs2, fd2):
      ([], ({==}, (Wt, ({==}, (gf, Lrz.QC{{==}, {==}, h0, xb, tb, ew})))))

# Exported: the start's batch end (QA): nothing to run (lce's RUN0), QB
def FED0A(-c: C.Cb, +bspec: Bool, +bp: U32, +bp2: U32, xs: List<&1, C.Sx>, fd: Pl.Found, +bspec2: Bool, +bp3: U32, t: C.Rt, +st: Pl.PSt, +tot0: U32, +cf: Rn.Cf, +t16: Nat, +spec3: Bool, +p4: U32, t3: C.Rt, +Wt: List<&2, U32>, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat,
    +ec: {c == C.start(Rn.depth()) : C.Cb}, +ex: {xs == [] : List<&1, C.Sx>}, +et: {t == Lrq.t0() : C.Rt}, +h1: {bp2 == 0 : U32}, +h2: {bp3 == 0 : U32}, +ew: {Wt == [] : List<&2, U32>},
    +gf: Lrz.GF(cf, z), +tb3: Lrz.TBF<t3, z, spec3, Rn.cf_size(cf), Rn.cf_look(cf), Rn.cf_k(cf), bp3, p4>)
    -> Lrz.NXI(Rn.run_b(Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, c, st, tot0, cf, t16, spec3, p4, t3), Wt, z, K, out, e, lim, e32):
  +F = Rn.fuel_of(cf)
  +Et = Equal.trans(C.Cr, Rn.run(xs, c, F), Rn.run([], c, F), C.Cr{C.Ch{Rr.start(Array.new(U32, 0n, 0), 0, False{}, Rn.depth()), 0, []}, 0, [], False{}}, Equal.cong(List<&1, C.Sx>, C.Cr, q => Rn.run(q, c, F), xs, [], ex),
    Equal.trans(C.Cr, Rn.run([], c, F), Rn.run([], C.start(Rn.depth()), F), C.Cr{C.Ch{Rr.start(Array.new(U32, 0n, 0), 0, False{}, Rn.depth()), 0, []}, 0, [], False{}}, Equal.cong(C.Cb, C.Cr, q => Rn.run([], q, F), c, C.start(Rn.depth()), ec), Ld0.RUN0(C.Ch{Rr.start(Array.new(U32, 0n, 0), 0, False{}, Rn.depth()), 0, []}, 0, F)))
  (%Equal.sym(C.Cr, Rn.run(xs, c, F), C.Cr{C.Ch{Rr.start(Array.new(U32, 0n, 0), 0, False{}, Rn.depth()), 0, []}, 0, [], False{}}, Et) : Lrz.NXI(Rn.nx_both((_, C.specs(t, 16384n, C.E0())), cf, t16, st, bspec, bp, bp2, tot0, bspec2, bp3, spec3, p4, t3), Wt, z, K, out, e, lim, e32);
    ZQB(Rn.found(C.st_list(C.specs(t, 16384n, C.E0()), []), 0n, 0n, []), cf, t16, st, bspec, bp, bp2, tot0, bspec2, bp3, spec3, p4, t3, Wt, z, K, out, e, lim, e32, ew, gf,
      Equal.cong(C.Rt, List<&1, C.Sx>, q => Lrq.dec(q), t, Lrq.t0(), et), h1, h2, tb3))

# Exported: the dummy region's batch end (QB): its batch runs to nothing
# (lbnd's DC0), QC
def FED0B(-c: C.Cb, +bspec: Bool, +bp: U32, +bp2: U32, xs: List<&1, C.Sx>, fd: Pl.Found, +bspec2: Bool, +bp3: U32, t: C.Rt, +st: Pl.PSt, +tot0: U32, +cf: Rn.Cf, +t16: Nat, +spec3: Bool, +p4: U32, t3: C.Rt, +Wt: List<&2, U32>, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat,
    +ec: {c == C.start(Rn.depth()) : C.Cb}, +ex: {xs == Lrq.dec(Lrq.t0()) : List<&1, C.Sx>}, +h1: {bp2 == 0 : U32}, +ew: {Wt == [] : List<&2, U32>},
    +gf: Lrz.GF(cf, z), +tb: Lrz.TBF<t, z, bspec2, Rn.cf_size(cf), Rn.cf_look(cf), Rn.cf_k(cf), bp2, bp3>, +tb3: Lrz.TBF<t3, z, spec3, Rn.cf_size(cf), Rn.cf_look(cf), Rn.cf_k(cf), bp3, p4>)
    -> Lrz.NXI(Rn.run_b(Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, c, st, tot0, cf, t16, spec3, p4, t3), Wt, z, K, out, e, lim, e32):
  +F = Rn.fuel_of(cf)
  +Et = Equal.trans(C.Cr, Rn.run(xs, c, F), Rn.run(Lrq.dec(Lrq.t0()), c, F), C.Cr{C.Ch{Rr.start(Array.new(U32, 0n, 0), 0, False{}, Rn.depth()), 0, []}, 0, [], False{}}, Equal.cong(List<&1, C.Sx>, C.Cr, q => Rn.run(q, c, F), xs, Lrq.dec(Lrq.t0()), ex),
    Equal.trans(C.Cr, Rn.run(Lrq.dec(Lrq.t0()), c, F), Rn.run(Lrq.dec(Lrq.t0()), C.start(Rn.depth()), F), C.Cr{C.Ch{Rr.start(Array.new(U32, 0n, 0), 0, False{}, Rn.depth()), 0, []}, 0, [], False{}}, Equal.cong(C.Cb, C.Cr, q => Rn.run(Lrq.dec(Lrq.t0()), q, F), c, C.start(Rn.depth()), ec), Lbnd.DC0(C.Ch{Rr.start(Array.new(U32, 0n, 0), 0, False{}, Rn.depth()), 0, []}, 0, F)))
  (%Equal.sym(C.Cr, Rn.run(xs, c, F), C.Cr{C.Ch{Rr.start(Array.new(U32, 0n, 0), 0, False{}, Rn.depth()), 0, []}, 0, [], False{}}, Et) : Lrz.NXI(Rn.nx_both((_, C.specs(t, 16384n, C.E0())), cf, t16, st, bspec, bp, bp2, tot0, bspec2, bp3, spec3, p4, t3), Wt, z, K, out, e, lim, e32);
    ZQC(Rn.found(C.st_list(C.specs(t, 16384n, C.E0()), []), 0n, 0n, []), cf, t16, st, bspec, bp, bp2, tot0, bspec2, bp3, spec3, p4, t3, Wt, z, K, out, e, lim, e32, ew, gf, h1,
      Lrz.DECB(t, z, bspec2, Rn.cf_size(cf), Rn.cf_look(cf), Rn.cf_k(cf), bp2, bp3, tb), tb3))

def main() -> Unit:
  Unit{}
