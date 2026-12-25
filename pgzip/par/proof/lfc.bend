# The first batch's chain (PAR-PLAN.md 12, xpb 58's task 2): QC -> QD at
# the first batch's last read. lfst's FROUNDS when the first view is not
# empty is FD (FRD: its RE and RZ cases cannot be), then as lbe's batch end
# (BEW). No law.
import Base
import ../../../deflate/deflate.bend as D
import ../../../deflate/proof/spec.bend as S
import ../../../deflate/proof/reader.bend as Rd
import ../../../deflate/proof/wput.bend as Wp
import ../../../gzip-frame/proof/gs4.bend as R4
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/nat.bend as Nt
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/packed.bend as Pk
import ../../plan.bend as Pl
import ../chain.bend as C
import ../run.bend as Rn
import ./lround.bend as Lr
import ./lrg.bend as Lrg
import ./lcr2.bend as Lcr2
import ./lrd.bend as Lrd
import ./lhv.bend as Lhv
import ./lhf.bend as Lhf
import ./lfst.bend as Lfs
import ./lvw0.bend as Lw0
import ./lvw1.bend as Lw1
import ./lvw2.bend as Lw2
import ./lvw3.bend as Lw3
import ./lvw4.bend as Lw4
import ./lvq.bend as Lvq
import ./lvq2.bend as Lvq2
import ./lvn.bend as Lvn
import ./lrq.bend as Lrq
import ./lbt.bend as Lb
import ./lbnd.bend as Lbnd
import ./lrz.bend as Lrz
import ./lbe.bend as Lbe

def vdn(+v: Lrg.Vd) -> U32:
  match v:
    case Lrg.Vd{+I, +N, +n, +d, +ok, +k, +inb, +eof, +vs, +stop}:
      n

def lnil(+l: List<&2, Lrg.Vd>) -> Bool:
  match l:
    case Nil{}:
      True{}
    case Con{+h, +t}:
      False{}

def lhd(+l: List<&2, Lrg.Vd>, +v: Lrg.Vd) -> Lrg.Vd:
  match l:
    case Nil{}:
      v
    case Con{+h, +t}:
      h

# Exported: lfst's FROUNDS with rounds left, the first view not empty: FD
def FRD(+p: Nat, +vds: List<&2, Lrg.Vd>, +K: R4.Km, +z: List<&2, U32>, +e: Nat, +lim: U32, +Q: Nat, +out: List<&2, U32>, +Wb: List<&2, U32>, +ml: Nat, +e0: Nat, +Pv: Nat, +Q6: Nat, +e32: Nat, +B: Nat, +Tq: Lcr2.Vq, +fuel: Nat, +hk: {R4.isok(K) == True{} : Bool}, +hB0: {Nat.is_lt(0n, B) == True{} : Bool}, +h1: {Nat.is_lt(e0, 2n) == False{} : Bool}, +e15: Nat, +h15: {e15 == 15n : Nat}, +hQ: {S.p2(e15) == Q : Nat}, +pq: U32, +hp: {U32.to_nat(pq) == Q : Nat}, +hp32: {pq == 32768 : U32}, +h32e: {e32 == 32n : Nat}, +I0: Nat, +N0: Nat, +eof0: Bool, +base: U32, +stop0: U32, -hd: Bool, +vr: Lcr2.VR<z, e, lim, Q, ml, e0, Pv, Q6, e32, Lcr2.obn(out, Wb, Q), B, hd, I0, N0, eof0, base, stop0, vds, Tq>, +fv: Lfs.FV(vds, base, K, z, out), +hwb0: Lr.OUP(0n, [], out, [], Wb), +v0: Lrg.Vd, +vt0: List<&2, Lrg.Vd>, +hv0: {vds == Con{v0, vt0} : List<&2, Lrg.Vd>}, +hn0: {U32.is_eq(vdn(v0), 0) == False{} : Bool}) -> Lfs.FJ<1n+p, vds, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel, base>:
  match vr:
    case Lcr2.RE{+ev, +et}:
      Nt.clash.ft(Lfs.FJ<1n+p, vds, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel, base>, Equal.sym(Bool, True{}, False{}, Equal.cong(List<&2, Lrg.Vd>, Bool, l => lnil(l), [], Con{v0, vt0}, Equal.trans(List<&2, Lrg.Vd>, [], vds, Con{v0, vt0}, Equal.sym(List<&2, Lrg.Vd>, vds, [], ev), hv0))))
    case Lcr2.RZ{+vd2, +vt, +ev, +hz, +pv, +zI, +zN, +zn, +zd, +zk, +zinb, +zeof, +zvs, +zstop, +hvd}:
      +e1 = Equal.trans(List<&2, Lrg.Vd>, Con{vd2, vt}, vds, Con{v0, vt0}, Equal.sym(List<&2, Lrg.Vd>, vds, Con{vd2, vt}, ev), hv0)
      +e2 = Equal.cong(List<&2, Lrg.Vd>, Lrg.Vd, l => lhd(l, vd2), Con{vd2, vt}, Con{v0, vt0}, e1)
      +e3 = Equal.trans(U32, zn, vdn(vd2), vdn(v0), Equal.cong(Lrg.Vd, U32, x => vdn(x), Lrg.Vd{zI, zN, zn, zd, False{}, zk, zinb, zeof, zvs, zstop}, vd2, Equal.sym(Lrg.Vd, vd2, Lrg.Vd{zI, zN, zn, zd, False{}, zk, zinb, zeof, zvs, zstop}, hvd)), Equal.cong(Lrg.Vd, U32, x => vdn(x), vd2, v0, e2))
      +e4 = Equal.trans(Bool, U32.is_eq(vdn(v0), 0), U32.is_eq(zn, 0), True{}, Equal.cong(U32, Bool, x => U32.is_eq(x, 0), vdn(v0), zn, Equal.sym(U32, zn, vdn(v0), e3)), (%hvd : Lcr2.ZE(Lrg.vsx(z, _, ml, e0)); hz))
      Nt.clash.ft(Lfs.FJ<1n+p, vds, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel, base>, Equal.trans(Bool, False{}, U32.is_eq(vdn(v0), 0), True{}, Equal.sym(Bool, U32.is_eq(vdn(v0), 0), False{}, hn0), e4))
    case Lcr2.RN{+vd2, +vt, +ev, +inb2, +Sx, +hs, +hib, +hst, +hSN, +hr, +N2, +d2, +n2, +eof2, +hN, +he, +P2, +vv2, +stop2, +hy2, +hB, +hsx, +hne, +pv, +ok2, +k2, +vs2, +hvd, +vx}:
      %Equal.sym(List<&2, Lrg.Vd>, vds, Con{vd2, vt}, ev) : Lfs.FJ<1n+p, _, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel, base>
      Lfs.FOJD(p, Con{vd2, vt}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel, hk, hB0, h1, e15, h15, hQ, pq, hp, hp32, h32e, base, Lrd.RXJ(C.Cr{Lfs.sch(e), base, Con{Lrg.vsx(z, vd2, ml, e0), Lrg.vsxs(z, vt, ml, e0)}, False{}}, Nat.add(B, Lcr2.mesv(B, vt)), False{}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel, Lfs.RN10(K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel, hk, hB0, I0, base, vd2, vt, inb2, Sx, N2, d2, n2, eof2, P2, vv2, stop2, hy2, hB, hsx, hne, pv, False{}, Lfs.FVP(Nat.add(I0, Sx), N2, n2, d2, ok2, k2, inb2, eof2, stop2, vs2, vt, base, K, z, out, (%hvd : Lfs.FV(Con{_, vt}, base, K, z, out); (%ev : Lfs.FV(_, base, K, z, out); fv))), hwb0, Lfs.FVC(Nat.add(I0, Sx), N2, n2, d2, ok2, k2, inb2, eof2, stop2, vs2, vt, base, K, z, out, (%hvd : Lfs.FV(Con{_, vt}, base, K, z, out); (%ev : Lfs.FV(_, base, K, z, out); fv))))))
    case Lcr2.RG{+vd2, +vt, +ev, +inb2, +Sx, +hs, +hib, +hst, +hSN, +hr, +N2, +d2, +n2, +eof2, +hN, +he, +P2, +vv2, +stop2, +hy2, +hB, +key, +hyk, +hsg, +pv, +ok2, +k2, +vs2, +hvd, +vx}:
      %Equal.sym(List<&2, Lrg.Vd>, vds, Con{vd2, vt}, ev) : Lfs.FJ<1n+p, _, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel, base>
      %Equal.sym(Lrg.Vd, vd2, Lrg.Vd{Nat.add(I0, Sx), N2, n2, d2, ok2, k2, inb2, eof2, stop2, vs2}, hvd) : Lfs.FJ<1n+p, Con{_, vt}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel, base>
      Lfs.FOJD(p, Con{Lrg.Vd{Nat.add(I0, Sx), N2, n2, d2, ok2, k2, inb2, eof2, stop2, vs2}, vt}, K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel, hk, hB0, h1, e15, h15, hQ, pq, hp, hp32, h32e, base, Lfs.FRG(Lcr2.hitv(Lrg.vsx(z, Lrg.Vd{Nat.add(I0, Sx), N2, n2, d2, ok2, k2, inb2, eof2, stop2, vs2}, ml, e0), Lfs.sch(e), base, lim, e), Lhf.hflv(Lrg.vsx(z, Lrg.Vd{Nat.add(I0, Sx), N2, n2, d2, ok2, k2, inb2, eof2, stop2, vs2}, ml, e0), Lfs.sch(e), base, lim, e), K, z, e, lim, Q, out, Wb, ml, e0, Pv, Q6, e32, B, Tq, fuel, hk, hB0, h1, e15, h15, hQ, pq, hp, hp32, h32e, I0, N0, eof0, base, stop0, hd, False{}, vt, inb2, Sx, N2, d2, n2, eof2, P2, vv2, stop2, hy2, hB, key, hyk, pv, ok2, k2, vs2, vx, (%hvd : Lcr2.SGE(Lrg.vsx(z, _, ml, e0), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I0, Sx), N2))), n2, inb2, eof2, stop2, key); hsg), Lfs.FVP(Nat.add(I0, Sx), N2, n2, d2, ok2, k2, inb2, eof2, stop2, vs2, vt, base, K, z, out, (%hvd : Lfs.FV(Con{_, vt}, base, K, z, out); (%ev : Lfs.FV(_, base, K, z, out); fv))), hwb0, Lfs.FVC(Nat.add(I0, Sx), N2, n2, d2, ok2, k2, inb2, eof2, stop2, vs2, vt, base, K, z, out, (%hvd : Lfs.FV(Con{_, vt}, base, K, z, out); (%ev : Lfs.FV(_, base, K, z, out); fv))), Lcr2.RG{Lrg.Vd{Nat.add(I0, Sx), N2, n2, d2, ok2, k2, inb2, eof2, stop2, vs2}, vt, {==}, inb2, Sx, hs, hib, hst, hSN, hr, N2, d2, n2, eof2, hN, he, P2, vv2, stop2, hy2, hB, key, hyk, (%hvd : Lcr2.SGE(Lrg.vsx(z, _, ml, e0), Arr.AR.toArr(Pk.packr(d2, Wp.win(z, Nat.add(I0, Sx), N2))), n2, inb2, eof2, stop2, key); hsg), pv, ok2, k2, vs2, {==}, vx}, {==}, {==}))

# Exported: lvq2's FB1 for a batch of at least one region, rounds left: FD
def FB1D(+k0: U32, +t0: List<&2, U32>, +k: Nat, +hkp: {Nat.is_lt(0n, k) == True{} : Bool}, +K: R4.Km, +z: List<&2, U32>, +spec: Bool, +size: U32, +look: U32, +cs: U32, +d: Nat, +e: Nat, +lim: U32, +Pc: Nat, +vv: Nat,
    +e32: Nat, +h32e: {e32 == 32n : Nat}, +out: List<&2, U32>, +Wb: List<&2, U32>, +B: Nat, +fuel: Nat,
    +hsz: {U32.to_nat(size) == Pk.lenn(z) : Nat}, +hz: {Nat.is_lt(Rd.e8(Pk.lenn(z)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    +hzc: {Nat.is_lt(Nat.add(Pk.lenn(z), U32.to_nat(cs)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}, +hc0: {Nat.is_lt(0n, U32.to_nat(cs)) == True{} : Bool},
    +hcl: {U32.to_nat((cs + look : U32)) == Nat.add(U32.to_nat(cs), U32.to_nat(look)) : Nat}, +hlk: {Nat.is_lt(1027n, 1n+U32.to_nat(look)) == True{} : Bool},
    +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2d: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +h6: {Nat.is_lt(6n+d, 32n) == True{} : Bool}, +hd29: {Nat.is_lt(d, 29n) == True{} : Bool},
    +hc1: {Nat.is_lt(Nat.add(U32.to_nat((cs + look : U32)), 15n), Lk.Bd(d)) == True{} : Bool},
    +hc3: {Nat.is_lt(Nat.add(Rd.e8(Nat.add(U32.to_nat(cs), U32.to_nat((cs + look : U32)))), 64n), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    +hcB: {Nat.is_lt(Nat.add(U32.to_nat((cs + look : U32)), Nat.add(4n, Lcr2.obn(out, Wb, S.p2(15n)))), B) == True{} : Bool}, +cf: Lr.CF(Pc, e, lim, S.p2(15n)),
    +hv: {Nat.is_lt(2n+vv, 32n) == True{} : Bool}, +hzv: {Nat.is_lt(Pk.lenn(z), Arr.AR.P2(vv)) == True{} : Bool}, +hLL: {U32.is_lt(lim, C.pl_lim(17n)) == False{} : Bool},
    +hp0: {U32.is_lt(0, size) == True{} : Bool}, +hw: {Nat.is_lt(Nat.add(U32.to_nat(0), Nat.mul(List.length(&2, U32, Con{k0, t0}), U32.to_nat(cs))), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    +hk: {R4.isok(K) == True{} : Bool}, +hB0: {Nat.is_lt(0n, B) == True{} : Bool}, +e15: Nat, +h15: {e15 == 15n : Nat}, +hQ: {S.p2(e15) == S.p2(15n) : Nat},
    +pq: U32, +hp: {U32.to_nat(pq) == S.p2(15n) : Nat}, +hp32: {pq == 32768 : U32},
    +ch: R4.CH(K, True{}, z, out), +hwb0: Lr.OUP(0n, [], out, [], Wb))
    -> Lfs.FJ<k, Lw2.bvs(Con{k0, t0}, spec, size, look, cs, 0, d), K, z, e, lim, S.p2(15n), out, Wb, 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, B, Lvq.lvh(Con{k0, t0}, size, look, cs, 0), fuel, 0>:
  match k:
    case 0n:
      Nt.clash.ft(Lfs.FJ<0n, Lw2.bvs(Con{k0, t0}, spec, size, look, cs, 0, d), K, z, e, lim, S.p2(15n), out, Wb, 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, B, Lvq.lvh(Con{k0, t0}, size, look, cs, 0), fuel, 0>, hkp)
    case 1n+(+p):
      FRD(p, Lw2.bvs(Con{k0, t0}, spec, size, look, cs, 0, d), K, z, e, lim, S.p2(15n), out, Wb, 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, B, Lvq.lvh(Con{k0, t0}, size, look, cs, 0), fuel, hk, hB0, {==}, e15, h15, hQ, pq, hp, hp32, h32e,
        U32.to_nat(0), U32.to_nat(Rn.vw_n(size, look, cs, 0)), U32.is_eq(Rn.vw_n(size, look, cs, 0), Lw0.vlf(size, 0)), 0, (0 << 3n : U32), True{},
        Lvq.VRH(Con{k0, t0}, z, spec, size, look, cs, d, e, lim, Pc, vv, e32, h32e, Lcr2.obn(out, Wb, S.p2(15n)), B, 0, hsz, hz, hzc, hc0, hcl, hlk, hd32, h2d, h6, hd29, hc1, hc3, hcB, cf, hv, hzv, hLL, hp0, hw),
        Lvq2.FVB(Con{k0, t0}, K, z, out, spec, size, look, cs, d, hcl, hc0, hp0, ch), hwb0,
        Lrg.Vd{U32.to_nat(0), U32.to_nat(Rn.vw_n(size, look, cs, 0)), Rn.vw_n(size, look, cs, 0), d, U32.is_lt((k0 >> 3n : U32), Rn.vw_n(size, look, cs, 0)), k0, 0, U32.is_eq(Rn.vw_n(size, look, cs, 0), Lw0.vlf(size, 0)), Lw1.vvs(size, cs, 0), D.pick(U32.is_eq(Lw1.vvs(size, cs, 0), 4294967295), Lw1.vvs(size, cs, 0), (Lw1.vss(spec, size, cs, 0) << 3n : U32))}, Lw2.bvs(t0, spec, size, look, cs, (0 + cs : U32), d), Lw2.BV1(k0, t0, spec, size, look, cs, 0, d), Lvq.NZV(size, look, cs, 0, hcl, hc0, hp0))

# FD's rounds and the rest of the batch's end (lbe's BEW)
def FED0C3(-c: C.Cb, +bspec: Bool, +bp: U32, +bp2: U32, xs: List<&1, C.Sx>, fd: Pl.Found, +bspec2: Bool, +bp3: U32, t: C.Rt, +st: Pl.PSt, +tot0: U32, +cf: Rn.Cf, +t16: Nat, +spec3: Bool, +p4: U32, t3: C.Rt, +Wt: List<&2, U32>, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +hlim: {lim == Rn.lim() : U32}, +he: {e == Rn.depth() : Nat},
    +csx: U32, +k0: U32, +t0: List<&2, U32>, +B2: Nat, +hB2: {Nat.is_lt(0n, B2) == True{} : Bool}, +ec: {c == C.start(Rn.depth()) : C.Cb}, +hxs: {xs == Lrg.vsxs(z, Lw2.bvs(Con{k0, t0}, bspec, Rn.cf_size(cf), Rn.cf_look(cf), csx, 0, 17n), 16384n, C.E0()) : List<&1, C.Sx>},
    +gf: Lrz.GF(cf, z), +tb: Lrz.TBF<t, z, bspec2, Rn.cf_size(cf), Rn.cf_look(cf), Rn.cf_k(cf), bp2, bp3>, +tb3: Lrz.TBF<t3, z, spec3, Rn.cf_size(cf), Rn.cf_look(cf), Rn.cf_k(cf), bp3, p4>, +nv: Lvn.NV<Lvq.lvh(Con{k0, t0}, Rn.cf_size(cf), Rn.cf_look(cf), csx, 0), Rn.cf_size(cf), Rn.cf_look(cf), bp2>,
    +dd: Lfs.FJ<U32.to_nat(256), Lw2.bvs(Con{k0, t0}, bspec, Rn.cf_size(cf), Rn.cf_look(cf), csx, 0, 17n), K, z, e, lim, S.p2(15n), out, Wt, 16384n, 17n, Arr.AR.P2(16n), S.p2(16n), e32, B2, Lvq.lvh(Con{k0, t0}, Rn.cf_size(cf), Rn.cf_look(cf), csx, 0), Rn.fuel_of(cf), 0>)
    -> Lrz.NXI(Rn.run_b(Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, c, st, tot0, cf, t16, spec3, p4, t3), Wt, z, K, out, e, lim, e32):
  match dd:
    case Lfs.FJD{+vt1, +p, +J, +cz2, +h2, +eq, +ro, +le0, +st0}:
      match ro:
        case Lrd.RD{+J2, +cz3, +h3, +eq3, +cri3, +le3, +st3}:
          match cz3:
            case Lcr2.Cz{+w3, +j3, +d3, +I3, +N3, +n3, +eof3, +P3, +v3, +base3, +stop3, +G3, +m3, +son3, +vds3}:
              +Fu = Rn.fuel_of(cf)
              +E2 = Equal.cong(Nat, C.Cr, q => C.ch_rounds(U32.to_nat(256), C.Cr{Lfs.sch(q), 0, Lrg.vsxs(z, Lw2.bvs(Con{k0, t0}, bspec, Rn.cf_size(cf), Rn.cf_look(cf), csx, 0, 17n), 16384n, 17n), False{}}, Fu, lim, e), Rn.depth(), e, Equal.sym(Nat, e, Rn.depth(), he))
              +Et = Equal.trans(C.Cr, Rn.run(xs, c, Fu), C.chain(U32.to_nat(256), Fu, Lrg.vsxs(z, Lw2.bvs(Con{k0, t0}, bspec, Rn.cf_size(cf), Rn.cf_look(cf), csx, 0, 17n), 16384n, 17n), C.start(Rn.depth()), lim, e), Lcr2.crz(Lcr2.Cz{w3, j3, d3, I3, N3, n3, eof3, P3, v3, base3, stop3, G3, m3, son3, vds3}, z, e, 16384n, 17n, h3), Lrz.EQRUN(Fu, xs, c, Lrg.vsxs(z, Lw2.bvs(Con{k0, t0}, bspec, Rn.cf_size(cf), Rn.cf_look(cf), csx, 0, 17n), 16384n, 17n), C.start(Rn.depth()), lim, e, hxs, ec, hlim, he),
                Equal.trans(C.Cr, C.chain(U32.to_nat(256), Fu, Lrg.vsxs(z, Lw2.bvs(Con{k0, t0}, bspec, Rn.cf_size(cf), Rn.cf_look(cf), csx, 0, 17n), 16384n, 17n), C.start(Rn.depth()), lim, e), C.ch_rounds(U32.to_nat(256), C.Cr{Lfs.sch(e), 0, Lrg.vsxs(z, Lw2.bvs(Con{k0, t0}, bspec, Rn.cf_size(cf), Rn.cf_look(cf), csx, 0, 17n), 16384n, 17n), False{}}, Fu, lim, e), Lcr2.crz(Lcr2.Cz{w3, j3, d3, I3, N3, n3, eof3, P3, v3, base3, stop3, G3, m3, son3, vds3}, z, e, 16384n, 17n, h3), E2, Equal.trans(C.Cr, C.ch_rounds(U32.to_nat(256), C.Cr{Lfs.sch(e), 0, Lrg.vsxs(z, Lw2.bvs(Con{k0, t0}, bspec, Rn.cf_size(cf), Rn.cf_look(cf), csx, 0, 17n), 16384n, 17n), False{}}, Fu, lim, e), C.ch_rounds(p, Lcr2.crz(cz2, z, e, 16384n, 17n, h2), Fu, lim, e), Lcr2.crz(Lcr2.Cz{w3, j3, d3, I3, N3, n3, eof3, P3, v3, base3, stop3, G3, m3, son3, vds3}, z, e, 16384n, 17n, h3), eq, eq3)))
              (%Equal.sym(C.Cr, Rn.run(xs, c, Fu), Lcr2.crz(Lcr2.Cz{w3, j3, d3, I3, N3, n3, eof3, P3, v3, base3, stop3, G3, m3, son3, vds3}, z, e, 16384n, 17n, h3), Et) : Lrz.NXI(Rn.nx_both((_, C.specs(t, 16384n, C.E0())), cf, t16, st, bspec, bp, bp2, tot0, bspec2, bp3, spec3, p4, t3), Wt, z, K, out, e, lim, e32);
                Lbe.BEW(w3, j3, d3, I3, N3, n3, eof3, P3, v3, base3, stop3, G3, m3, son3, vds3, Rn.found(C.st_list(C.specs(t, 16384n, C.E0()), []), 0n, 0n, []), cf, t16, st, bspec, bp, bp2, tot0, bspec2, bp3, spec3, p4, t3, Wt, Lk.lapp(J, J2), B2, Lvq.lvh(Con{k0, t0}, Rn.cf_size(cf), Rn.cf_look(cf), csx, 0), z, K, out, e, lim, e32, gf,
                  Lrz.EMPW(w3, j3, d3, I3, N3, n3, eof3, P3, v3, base3, stop3, G3, m3, son3, vds3, Wt, Lk.lapp(J, J2), z, K, out, e, lim, e32, B2, Lvq.lvh(Con{k0, t0}, Rn.cf_size(cf), Rn.cf_look(cf), csx, 0), Lrz.NRM(Lcr2.Cz{w3, j3, d3, I3, N3, n3, eof3, P3, v3, base3, stop3, G3, m3, son3, vds3}, J, J2, Wt, z, K, out, e, lim, e32, B2, Lvq.lvh(Con{k0, t0}, Rn.cf_size(cf), Rn.cf_look(cf), csx, 0), cri3)),
                  hB2, nv, Lrz.DECB(t, z, bspec2, Rn.cf_size(cf), Rn.cf_look(cf), Rn.cf_k(cf), bp2, bp3, tb), tb3))

# the batch's first key and the rest: FB1D, LVT's NV
def FED0C2(-c: C.Cb, +bspec: Bool, +bp: U32, +bp2: U32, xs: List<&1, C.Sx>, fd: Pl.Found, +bspec2: Bool, +bp3: U32, t: C.Rt, +st: Pl.PSt, +tot0: U32, +cf: Rn.Cf, +t16: Nat, +spec3: Bool, +p4: U32, t3: C.Rt, +Wt: List<&2, U32>, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +hk: {R4.isok(K) == True{} : Bool}, +e15: Nat, +h15: {e15 == 15n : Nat}, +hQ: {S.p2(e15) == S.p2(15n) : Nat}, +pq: U32, +hp: {U32.to_nat(pq) == S.p2(15n) : Nat}, +hp32: {pq == 32768 : U32}, +h32e: {e32 == 32n : Nat}, +he: {e == Rn.depth() : Nat}, +hlim: {lim == Rn.lim() : U32},
    +hz: {Nat.is_lt(Rd.e8(Pk.lenn(z)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}, +hlk: {Nat.is_lt(1027n, 1n+U32.to_nat(Rn.cf_look(cf))) == True{} : Bool}, +Pc: Nat, +vv: Nat, +cfx: Lr.CF(Pc, e, lim, S.p2(15n)),
    +hv: {Nat.is_lt(2n+vv, 32n) == True{} : Bool}, +hzv: {Nat.is_lt(Pk.lenn(z), Arr.AR.P2(vv)) == True{} : Bool}, +hLL: {U32.is_lt(lim, C.pl_lim(17n)) == False{} : Bool}, +ec: {c == C.start(Rn.depth()) : C.Cb}, +h0: {bp == 0 : U32}, +ew: {Wt == [] : List<&2, U32>}, +ch: R4.CH(K, True{}, z, out),
    +gf: Lrz.GF(cf, z), +tb: Lrz.TBF<t, z, bspec2, Rn.cf_size(cf), Rn.cf_look(cf), Rn.cf_k(cf), bp2, bp3>, +tb3: Lrz.TBF<t3, z, spec3, Rn.cf_size(cf), Rn.cf_look(cf), Rn.cf_k(cf), bp3, p4>, +hl: {Rn.cf_look(cf) == 130048 : U32}, +hsz: {U32.to_nat(Rn.cf_size(cf)) == Pk.lenn(z) : Nat}, +h0s: {U32.is_lt(0, Rn.cf_size(cf)) == True{} : Bool},
    +csx: U32, +crx: Lw4.CR<csx>, +l: List<&2, U32>, +hx0: {xs == Lrg.vsxs(z, Lw2.bvs(l, bspec, Rn.cf_size(cf), Rn.cf_look(cf), csx, 0, 17n), 16384n, C.E0()) : List<&1, C.Sx>}, +he20: {bp2 == Lrq.bnd(Rn.nreg(Rn.cf_size(cf), csx, Rn.cf_k(cf)), csx, 0) : U32},
    +ky: Sigma<&2, &2, U32, k0 => Sigma<&2, &2, List<&2, U32>, t0 => Sigma<&2, &2, {l == Con{k0, t0} : List<&2, U32>}, _ => {1n+List.length(&2, U32, t0) == Rn.nreg(Rn.cf_size(cf), csx, Rn.cf_k(cf)) : Nat}>>>)
    -> Lrz.NXI(Rn.run_b(Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, c, st, tot0, cf, t16, spec3, p4, t3), Wt, z, K, out, e, lim, e32):
  match ky:
    case (+k0, +ky1):
      match ky1:
        case (+t0, +ky2):
          match ky2:
            case (+ekys, +hlen):
              +NR = Rn.nreg(Rn.cf_size(cf), csx, Rn.cf_k(cf))
              +X = Nat.add(U32.to_nat((csx + Rn.cf_look(cf) : U32)), Nat.add(4n, Lcr2.obn(out, Wt, S.p2(15n))))
              +hxs = Equal.trans(List<&1, C.Sx>, xs, Lrg.vsxs(z, Lw2.bvs(l, bspec, Rn.cf_size(cf), Rn.cf_look(cf), csx, 0, 17n), 16384n, C.E0()), Lrg.vsxs(z, Lw2.bvs(Con{k0, t0}, bspec, Rn.cf_size(cf), Rn.cf_look(cf), csx, 0, 17n), 16384n, C.E0()), hx0,
                Equal.cong(List<&2, U32>, List<&1, C.Sx>, q => Lrg.vsxs(z, Lw2.bvs(q, bspec, Rn.cf_size(cf), Rn.cf_look(cf), csx, 0, 17n), 16384n, C.E0()), l, Con{k0, t0}, ekys))
              +hpk = Equal.trans(U32, Lvn.pk(t0, csx, 0), Lrq.bnd(1n+List.length(&2, U32, t0), csx, 0), bp2, Lbnd.PKB(t0, csx, 0),
                Equal.trans(U32, Lrq.bnd(1n+List.length(&2, U32, t0), csx, 0), Lrq.bnd(NR, csx, 0), bp2, Equal.cong(Nat, U32, q => Lrq.bnd(q, csx, 0), 1n+List.length(&2, U32, t0), NR, hlen), Equal.sym(U32, bp2, Lrq.bnd(NR, csx, 0), he20)))
              +hwN = Lbe.HW(z, Rn.cf_size(cf), 0, csx, Rn.cf_k(cf), e32, h32e, hsz, hz, Nt.u.lt(0, Rn.cf_size(cf), h0s), crx, Lbe.PRE(U32.to_nat(csx), Lw4.HC0(csx, crx)))
              FED0C3(c, bspec, bp, bp2, xs, fd, bspec2, bp3, t, st, tot0, cf, t16, spec3, p4, t3, Wt, z, K, out, e, lim, e32, hlim, he, csx, k0, t0, 1n+X, {==}, ec, hxs, gf, tb, tb3,
                (%hpk : Lvn.NV<Lvq.lvh(Con{k0, t0}, Rn.cf_size(cf), Rn.cf_look(cf), csx, 0), Rn.cf_size(cf), Rn.cf_look(cf), _>; Lvn.NVQ(Lvq.lvt(t0, Rn.cf_size(cf), Rn.cf_look(cf), csx, 0), Rn.cf_size(cf), Rn.cf_look(cf), csx, Lvn.pk(t0, csx, 0), crx, Lvn.LVT(t0, Rn.cf_size(cf), Rn.cf_look(cf), csx, 0, e32, h32e, h0s,
                  (%Equal.sym(Nat, 1n+List.length(&2, U32, t0), NR, hlen) : {Nat.is_lt(Nat.add(U32.to_nat(0), Nat.mul(_, U32.to_nat(csx))), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}; hwN)))),
                FB1D(k0, t0, U32.to_nat(256), {==}, K, z, bspec, Rn.cf_size(cf), Rn.cf_look(cf), csx, 17n, e, lim, Pc, vv, e32, h32e, out, Wt, 1n+X, Rn.fuel_of(cf), hsz, hz, Lw4.HZC(z, csx, e32, h32e, hz, crx), Lw4.HC0(csx, crx), Lvn.HCLL(csx, Rn.cf_look(cf), hl, crx), hlk,
                  {==}, {==}, {==}, {==}, Lvn.HC1L(csx, Rn.cf_look(cf), hl, crx), Lvn.HC3L(csx, Rn.cf_look(cf), hl, e32, h32e, crx), Nt.lt.self(X), cfx, hv, hzv, hLL, h0s,
                  (%Equal.sym(Nat, 1n+List.length(&2, U32, t0), NR, hlen) : {Nat.is_lt(Nat.add(U32.to_nat(0), Nat.mul(_, U32.to_nat(csx))), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}; hwN),
                  hk, {==}, e15, h15, hQ, pq, hp, hp32, ch, (%Equal.sym(List<&2, U32>, Wt, [], ew) : Lr.OUP(0n, [], out, [], _); Lfs.SWO(out))))

# Exported: the first batch's last read (QC, the chain fresh): the chain
# runs through the first batch (lvq2's FB1, FD), QD one batch on (ch: the
# member's law at the input's start)
def FED0C(-c: C.Cb, +bspec: Bool, +bp: U32, +bp2: U32, xs: List<&1, C.Sx>, fd: Pl.Found, +bspec2: Bool, +bp3: U32, t: C.Rt, +st: Pl.PSt, +tot0: U32, +cf: Rn.Cf, +t16: Nat, +spec3: Bool, +p4: U32, t3: C.Rt, +Wt: List<&2, U32>, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +hk: {R4.isok(K) == True{} : Bool}, +e15: Nat, +h15: {e15 == 15n : Nat}, +hQ: {S.p2(e15) == S.p2(15n) : Nat}, +pq: U32, +hp: {U32.to_nat(pq) == S.p2(15n) : Nat}, +hp32: {pq == 32768 : U32}, +h32e: {e32 == 32n : Nat}, +he: {e == Rn.depth() : Nat}, +hlim: {lim == Rn.lim() : U32},
    +hz: {Nat.is_lt(Rd.e8(Pk.lenn(z)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}, +hlk: {Nat.is_lt(1027n, 1n+U32.to_nat(Rn.cf_look(cf))) == True{} : Bool}, +Pc: Nat, +vv: Nat, +cfx: Lr.CF(Pc, e, lim, S.p2(15n)),
    +hv: {Nat.is_lt(2n+vv, 32n) == True{} : Bool}, +hzv: {Nat.is_lt(Pk.lenn(z), Arr.AR.P2(vv)) == True{} : Bool}, +hLL: {U32.is_lt(lim, C.pl_lim(17n)) == False{} : Bool}, +ec: {c == C.start(Rn.depth()) : C.Cb}, +h0: {bp == 0 : U32}, +ew: {Wt == [] : List<&2, U32>}, +ch: R4.CH(K, True{}, z, out),
    +gf: Lrz.GF(cf, z), +xb: Lrz.XBF<xs, z, bspec, Rn.cf_size(cf), Rn.cf_look(cf), Rn.cf_k(cf), bp, bp2>, +tb: Lrz.TBF<t, z, bspec2, Rn.cf_size(cf), Rn.cf_look(cf), Rn.cf_k(cf), bp2, bp3>, +tb3: Lrz.TBF<t3, z, spec3, Rn.cf_size(cf), Rn.cf_look(cf), Rn.cf_k(cf), bp3, p4>)
    -> Lrz.NXI(Rn.run_b(Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, c, st, tot0, cf, t16, spec3, p4, t3), Wt, z, K, out, e, lim, e32):
  match gf:
    case (+hl, +g1):
      match g1:
        case (+hsz, +h0s):
          match xb:
            case Lrz.XF{+csx, +crx, +hx, +he2}:
              +NR = Rn.nreg(Rn.cf_size(cf), csx, Rn.cf_k(cf))
              +l = Lw2.kys(NR, z, bspec, Rn.cf_size(cf), Rn.cf_look(cf), csx, 0, 17n)
              +hx0 = Equal.trans(List<&1, C.Sx>, xs, Lrg.vsxs(z, Lw2.bvs(Lw2.kys(NR, z, bspec, Rn.cf_size(cf), Rn.cf_look(cf), csx, bp, 17n), bspec, Rn.cf_size(cf), Rn.cf_look(cf), csx, bp, 17n), 16384n, C.E0()), Lrg.vsxs(z, Lw2.bvs(l, bspec, Rn.cf_size(cf), Rn.cf_look(cf), csx, 0, 17n), 16384n, C.E0()), hx,
                Equal.cong(U32, List<&1, C.Sx>, q => Lrg.vsxs(z, Lw2.bvs(Lw2.kys(NR, z, bspec, Rn.cf_size(cf), Rn.cf_look(cf), csx, q, 17n), bspec, Rn.cf_size(cf), Rn.cf_look(cf), csx, q, 17n), 16384n, C.E0()), bp, 0, h0))
              +he20 = Equal.trans(U32, bp2, Lrq.bnd(NR, csx, bp), Lrq.bnd(NR, csx, 0), he2, Equal.cong(U32, U32, q => Lrq.bnd(NR, csx, q), bp, 0, h0))
              FED0C2(c, bspec, bp, bp2, xs, fd, bspec2, bp3, t, st, tot0, cf, t16, spec3, p4, t3, Wt, z, K, out, e, lim, e32, hk, e15, h15, hQ, pq, hp, hp32, h32e, he, hlim, hz, hlk, Pc, vv, cfx, hv, hzv, hLL, ec, h0, ew, ch, (hl, (hsz, h0s)), tb, tb3, hl, hsz, h0s, csx, crx, l, hx0, he20,
                Lbe.KYH(l, NR, Lw2.KYL(NR, z, bspec, Rn.cf_size(cf), Rn.cf_look(cf), csx, 0, 17n), Lb.NR.lo(Rn.cf_size(cf), csx, Rn.cf_k(cf))))

# Exported: a batch's last read in any phase: run_b's answer is NXI (tb3:
# the batch just read; hP: the batch starts below the input's end, for QD;
# ch: the member's law, for QC)
def FED0I(-c: C.Cb, +bspec: Bool, +bp: U32, +bp2: U32, xs: List<&1, C.Sx>, fd: Pl.Found, +bspec2: Bool, +bp3: U32, t: C.Rt, +st: Pl.PSt, +tot0: U32, +cf: Rn.Cf, +t16: Nat, +spec3: Bool, +p4: U32, t3: C.Rt, +Wt: List<&2, U32>, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +hk: {R4.isok(K) == True{} : Bool}, +e15: Nat, +h15: {e15 == 15n : Nat}, +hQ: {S.p2(e15) == S.p2(15n) : Nat}, +pq: U32, +hp: {U32.to_nat(pq) == S.p2(15n) : Nat}, +hp32: {pq == 32768 : U32}, +h32e: {e32 == 32n : Nat}, +he: {e == Rn.depth() : Nat}, +hlim: {lim == Rn.lim() : U32},
    +hz: {Nat.is_lt(Rd.e8(Pk.lenn(z)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}, +hlk: {Nat.is_lt(1027n, 1n+U32.to_nat(Rn.cf_look(cf))) == True{} : Bool}, +Pc: Nat, +vv: Nat, +cfx: Lr.CF(Pc, e, lim, S.p2(15n)),
    +hv: {Nat.is_lt(2n+vv, 32n) == True{} : Bool}, +hzv: {Nat.is_lt(Pk.lenn(z), Arr.AR.P2(vv)) == True{} : Bool}, +hLL: {U32.is_lt(lim, C.pl_lim(17n)) == False{} : Bool},
    +hP: {Nat.is_lt(U32.to_nat(bp), U32.to_nat(Rn.cf_size(cf))) == True{} : Bool}, +ch: R4.CH(K, True{}, z, out), +tb3: Lrz.TBF<t3, z, spec3, Rn.cf_size(cf), Rn.cf_look(cf), Rn.cf_k(cf), bp3, p4>,
    +hq: Sigma<&2, &2, Lrz.GF(cf, z), _ => Lrz.RQ<c, [], xs, t, bspec, bp, bp2, bspec2, bp3, cf, Wt, z, K, out, e, lim, e32>>)
    -> Lrz.NXI(Rn.run_b(Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, c, st, tot0, cf, t16, spec3, p4, t3), Wt, z, K, out, e, lim, e32):
  match hq:
    case (+gf, +rq):
      match rq:
        case Lrz.QA{+ec, +er, +ex, +et, +h0, +h1, +h2, +ew}:
          Lbe.FED0A(c, bspec, bp, bp2, xs, fd, bspec2, bp3, t, st, tot0, cf, t16, spec3, p4, t3, Wt, z, K, out, e, lim, e32, ec, ex, et, h1, h2, ew, gf, tb3)
        case Lrz.QB{+ec, +er, +ex, +h0, +h1, +tb, +ew}:
          Lbe.FED0B(c, bspec, bp, bp2, xs, fd, bspec2, bp3, t, st, tot0, cf, t16, spec3, p4, t3, Wt, z, K, out, e, lim, e32, ec, ex, h1, ew, gf, tb, tb3)
        case Lrz.QC{+ec, +er, +h0, +xb, +tb, +ew}:
          FED0C(c, bspec, bp, bp2, xs, fd, bspec2, bp3, t, st, tot0, cf, t16, spec3, p4, t3, Wt, z, K, out, e, lim, e32, hk, e15, h15, hQ, pq, hp, hp32, h32e, he, hlim, hz, hlk, Pc, vv, cfx, hv, hzv, hLL, ec, h0, ew, ch, gf, xb, tb, tb3)
        case Lrz.QD{+w, +j, +d, +I, +N, +n, +eof, +P, +v, +base, +stop, +G, +m, +son, +vds, +Jall, +B, +Tq, +ec, +er, +cri, +hB0, +nv, +xb, +tb}:
          Lbe.FED0D(c, bspec, bp, bp2, xs, fd, bspec2, bp3, t, st, tot0, cf, t16, spec3, p4, t3, Wt, z, K, out, e, lim, e32, hk, e15, h15, hQ, pq, hp, hp32, h32e, he, hlim, hz, hlk, Pc, vv, cfx, hv, hzv, hLL, hP, w, j, d, I, N, n, eof, P, v, base, stop, G, m, son, vds, Jall, B, Tq, ec, er, cri, nv, gf, xb, tb, tb3)

def main() -> Unit:
  Unit{}
