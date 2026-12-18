# A run's regions counted (PAR-PLAN.md 10, the rest's item 2: H2 of the
# job count; written by gen_lrg.py): a run's regions are views whose
# spec_go ran (RNL), and from the first view's facts (lrg's VC: each next
# view at least a byte later, 8 inb < 2^32) a run has at most 2^29
# regions, so 6 jobs a region stay within 2^32 (RNB).
import Base
import ../../../deflate/proof/hblock.bend as Hb
import ../../../deflate/proof/stream.bend as St
import ../../../deflate/proof/wout.bend as Wo
import ../../../deflate/proof/wstep.bend as Ws
import ../../../gzip-frame/proof/gs4.bend as R4
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/nat.bend as Nt
import ../../../proof-kit/packed.bend as Pk
import ../chain.bend as C
import ./lgr.bend as Lg1
import ./ltab.bend as Tb
import ./lrep.bend as Rep
import ./lres.bend as Rs
import ./lacc.bend as Lacc
import ./lja.bend as Lj
import ./lfin.bend as Lfin
import ./lac.bend as La
import ./lhit1.bend as Lh1
import ./lhit2.bend as Lh2
import ./ljr1.bend as Ljr
import ./ljr3.bend as Ljr3
import ./lar.bend as Lar
import ./lrs.bend as Lrs
import ./lrs2.bend as Lrs2
import ./lrg.bend as Lrg
import ../../../deflate/proof/reader.bend as Rd
import ./lrun1.bend as Lrn1
import ./lhn1.bend as Hn3

# The run's regions
# -----------------

# Exported: after a view of 8 inb < 2^32, 8 (inb + lead) < 2^32 too
def VLD(fu: Nat, +z: List<&2, U32>, +Q: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, +e32: Nat, +I: Nat, +N: Nat, +n: U32, +d: Nat, +inb: U32, +vt: List<&2, Lrg.Vd>, vc: Lrg.VC<z, Q, lim, e0, m, P, Q6, e32, I, N, n, d, inb, vt>, +hf: {Lrg.VCZ(z, Q, lim, e0, m, P, Q6, e32, I, N, n, d, inb, vt, vc) == fu : Nat}, +hX: {Nat.is_lt(Rd.e8(U32.to_nat(inb)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}) -> {Nat.is_lt(Rd.e8(Nat.add(U32.to_nat(inb), Hn3.lead(vt))), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}:
  match fu:
    case 0n:
      match vc:
        case Lrg.VE{+e}:
          %Equal.sym(List<&2, Lrg.Vd>, vt, [], e) : {Nat.is_lt(Rd.e8(Nat.add(U32.to_nat(inb), Hn3.lead(_))), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}
          Hn3.VL0(U32.to_nat(inb), Arr.C4.Nat.up(e32, 1n), hX)
        case Lrg.VF{+I2, +N2, +n2, +d2, +k2, +inb2, +eof2, +vs2, +stop2, +vt2, +e, +pv}:
          %Equal.sym(List<&2, Lrg.Vd>, vt, Con{Lrg.Vd{I2, N2, n2, d2, False{}, k2, inb2, eof2, vs2, stop2}, vt2}, e) : {Nat.is_lt(Rd.e8(Nat.add(U32.to_nat(inb), Hn3.lead(_))), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}
          Hn3.VL0(U32.to_nat(inb), Arr.C4.Nat.up(e32, 1n), hX)
        case Lrg.VZ{+I2, +N2, +n2, +d2, +k2, +inb2, +eof2, +vs2, +stop2, +vt2, +e, +pv}:
          %Equal.sym(List<&2, Lrg.Vd>, vt, Con{Lrg.Vd{I2, N2, n2, d2, False{}, k2, inb2, eof2, vs2, stop2}, vt2}, e) : {Nat.is_lt(Rd.e8(Nat.add(U32.to_nat(inb), Hn3.lead(_))), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}
          Hn3.VL0(U32.to_nat(inb), Arr.C4.Nat.up(e32, 1n), hX)
        case Lrg.VN{+Sx, +N2, +n2, +d2, +ok2, +k2, +inb2, +eof2, +vs2, +stop2, +vt2, +e, +sw, +hsw, +hP1, +hN, +hI2, +hX2, +hK2, +hE2, +hS2, +ev2, +h6, +hEd, +pv}:
          Nt.clash0({Nat.is_lt(Rd.e8(Nat.add(U32.to_nat(inb), Hn3.lead(vt))), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}, Lrg.VCZ(z, Q, lim, e0, m, P, Q6, e32, Nat.add(I, Sx), N2, n2, d2, inb2, vt2, pv), Equal.sym(Nat, 1n+Lrg.VCZ(z, Q, lim, e0, m, P, Q6, e32, Nat.add(I, Sx), N2, n2, d2, inb2, vt2, pv), 0n, hf))
    case 1n+(+f2):
      match vc:
        case Lrg.VE{+e}:
          %Equal.sym(List<&2, Lrg.Vd>, vt, [], e) : {Nat.is_lt(Rd.e8(Nat.add(U32.to_nat(inb), Hn3.lead(_))), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}
          Hn3.VL0(U32.to_nat(inb), Arr.C4.Nat.up(e32, 1n), hX)
        case Lrg.VF{+I2, +N2, +n2, +d2, +k2, +inb2, +eof2, +vs2, +stop2, +vt2, +e, +pv}:
          %Equal.sym(List<&2, Lrg.Vd>, vt, Con{Lrg.Vd{I2, N2, n2, d2, False{}, k2, inb2, eof2, vs2, stop2}, vt2}, e) : {Nat.is_lt(Rd.e8(Nat.add(U32.to_nat(inb), Hn3.lead(_))), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}
          Hn3.VL0(U32.to_nat(inb), Arr.C4.Nat.up(e32, 1n), hX)
        case Lrg.VZ{+I2, +N2, +n2, +d2, +k2, +inb2, +eof2, +vs2, +stop2, +vt2, +e, +pv}:
          %Equal.sym(List<&2, Lrg.Vd>, vt, Con{Lrg.Vd{I2, N2, n2, d2, False{}, k2, inb2, eof2, vs2, stop2}, vt2}, e) : {Nat.is_lt(Rd.e8(Nat.add(U32.to_nat(inb), Hn3.lead(_))), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}
          Hn3.VL0(U32.to_nat(inb), Arr.C4.Nat.up(e32, 1n), hX)
        case Lrg.VN{+Sx, +N2, +n2, +d2, +ok2, +k2, +inb2, +eof2, +vs2, +stop2, +vt2, +e, +sw, +hsw, +hP1, +hN, +hI2, +hX2, +hK2, +hE2, +hS2, +ev2, +h6, +hEd, +pv}:
          %Equal.sym(List<&2, Lrg.Vd>, vt, Con{Lrg.Vd{Nat.add(I, Sx), N2, n2, d2, ok2, k2, inb2, eof2, vs2, stop2}, vt2}, e) : {Nat.is_lt(Rd.e8(Nat.add(U32.to_nat(inb), Hn3.lead(_))), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}
          Hn3.VLN(U32.to_nat(inb), U32.to_nat(sw), U32.to_nat(inb2), Hn3.lead(Con{Lrg.Vd{Nat.add(I, Sx), N2, n2, d2, ok2, k2, inb2, eof2, vs2, stop2}, vt2}), Hn3.lead(vt2), Arr.C4.Nat.up(e32, 1n),
            (%Equal.sym(Nat, U32.to_nat(sw), Sx, hsw) : {Nat.is_lt(0n, _) == True{} : Bool}; hP1), hI2,
            Hn3.LDC(Nat.add(I, Sx), N2, n2, d2, ok2, k2, inb2, eof2, vs2, stop2, vt2),
            VLD(f2, z, Q, lim, e0, m, P, Q6, e32, Nat.add(I, Sx), N2, n2, d2, inb2, vt2, pv, Equal.cong(Nat, Nat, w => Nt.prd(w), 1n+Lrg.VCZ(z, Q, lim, e0, m, P, Q6, e32, Nat.add(I, Sx), N2, n2, d2, inb2, vt2, pv), 1n+f2, hf), hX2))

# Exported: a run's regions are views that ran
def RNL(-K: R4.Km, -out: List<&2, U32>, +z: List<&2, U32>, -Q: Nat, -lim: U32, +e0: Nat, +m: Nat, -P: Nat, -Q6: Nat, -T0: Arr.D.BT, -W0: List<&2, U32>, -G0: List<&2, U32>, -done0: List<&2, U32>, -D0: List<&2, U32>, -kc: U32, -rs0: List<&2, Ljr.Rg>, -vds: List<&2, Lrg.Vd>, r: Lrg.RN<K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, rs0, vds>) -> {Nat.is_lt(Lrn1.RNZ(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, rs0, vds, r), Hn3.lead(vds)) == True{} : Bool}:
  match r:
    case Lrg.RS{+I, +N, +n, +d, +ok, +k, +inb, +eof, +vs, +stop, +vt, +evd, +x, +ks, +ms, +kk, +hs, +hk, +hW0, +ev, +T, +W, +G, +os, +done1, +D1, +done, +Dz, +cs, +hT, +hr, +hO, +hB, +hat, +ps, +jl, +key, +T2, +hT2, +jr, +es, +xm, +xa, +en}:
      %Equal.sym(List<&2, Lrg.Vd>, vds, Con{Lrg.Vd{I, N, n, d, ok, k, inb, eof, vs, stop}, vt}, evd) : {Nat.is_lt(0n, Hn3.lead(_)) == True{} : Bool}
      %Equal.sym(Bool, ok, True{}, Hn3.OKH(z, I, N, n, d, ok, k, inb, eof, vs, stop, m, e0, Ljr.Hr{x, I, N, n, d, ks, ms, n, inb, eof, vs, kk}, hs)) : {Nat.is_lt(0n, Hn3.lead(Con{Lrg.Vd{I, N, n, d, _, k, inb, eof, vs, stop}, vt})) == True{} : Bool}
      {==}
    case Lrg.RX{+I, +N, +n, +d, +ok, +k, +inb, +eof, +vs, +stop, +vt, +evd, +x, +ks, +ms, +kk, +hs, +hk, +hW0, +ev, +T, +W, +G, +os, +done1, +D1, +done, +Dz, +cs, +hT, +hr, +hO, +hB, +hat, +ps, +jl, +key, +T2, +hT2, +jr, +es, +xm, +xa, +hb, +pv}:
      %Equal.sym(List<&2, Lrg.Vd>, vds, Con{Lrg.Vd{I, N, n, d, ok, k, inb, eof, vs, stop}, vt}, evd) : {Nat.is_lt(1n+Lrn1.RNZ(K, out, z, Q, lim, e0, m, P, Q6, T2, Lk.lapp(Wo.tk(Q, os), []), Lk.lapp(Wo.dp(Q, os), G), done, Dz, Lfin.xq(x, inb), Con{Ljr.Rg{jl, Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}}, rs0}, vt, pv), Hn3.lead(_)) == True{} : Bool}
      %Equal.sym(Bool, ok, True{}, Hn3.OKH(z, I, N, n, d, ok, k, inb, eof, vs, stop, m, e0, Ljr.Hr{x, I, N, n, d, ks, ms, n, inb, eof, vs, kk}, hs)) : {Nat.is_lt(1n+Lrn1.RNZ(K, out, z, Q, lim, e0, m, P, Q6, T2, Lk.lapp(Wo.tk(Q, os), []), Lk.lapp(Wo.dp(Q, os), G), done, Dz, Lfin.xq(x, inb), Con{Ljr.Rg{jl, Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}}, rs0}, vt, pv), Hn3.lead(Con{Lrg.Vd{I, N, n, d, _, k, inb, eof, vs, stop}, vt})) == True{} : Bool}
      RNL(K, out, z, Q, lim, e0, m, P, Q6, T2, Lk.lapp(Wo.tk(Q, os), []), Lk.lapp(Wo.dp(Q, os), G), done, Dz, Lfin.xq(x, inb), Con{Ljr.Rg{jl, Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}}, rs0}, vt, pv)

# Exported: a run of 6 jobs a region stays within 2^32 jobs (lrun3's
# hn, with the regions' 6 jobs each)
def RNB(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +Q: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, +T0: Arr.D.BT, +W0: List<&2, U32>, +G0: List<&2, U32>, +done0: List<&2, U32>, +D0: List<&2, U32>, +kc: U32, +vds: List<&2, Lrg.Vd>, +r: Lrg.RN<K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds>, +e32: Nat, +h32e: {e32 == 32n : Nat}, +I0: Nat, +N0: Nat, +n0: U32, +d0: Nat, +ok0: Bool, +k0: U32, +inb0: U32, +eof0: Bool, +vs0: U32, +stop0: U32, +vt0: List<&2, Lrg.Vd>,
    +ev: {vds == Con{Lrg.Vd{I0, N0, n0, d0, ok0, k0, inb0, eof0, vs0, stop0}, vt0} : List<&2, Lrg.Vd>}, +vc: Lrg.VC<z, Q, lim, e0, m, P, Q6, e32, I0, N0, n0, d0, inb0, vt0>,
    +hX0: {Nat.is_lt(Rd.e8(U32.to_nat(inb0)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool})
    -> {Nat.is_lt(Hn3.b6(Lrn1.RNZ(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r)), 1n+Arr.AR.P2(e32)) == True{} : Bool}:
  Hn3.FIN(Lrn1.RNZ(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r), Hn3.lead(vds), Hn3.lead(vt0), U32.to_nat(inb0), e32, h32e, RNL(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r),
    (%Equal.sym(List<&2, Lrg.Vd>, vds, Con{Lrg.Vd{I0, N0, n0, d0, ok0, k0, inb0, eof0, vs0, stop0}, vt0}, ev) : {Nat.is_lt(Hn3.lead(_), 2n+Hn3.lead(vt0)) == True{} : Bool}; Hn3.LDC(I0, N0, n0, d0, ok0, k0, inb0, eof0, vs0, stop0, vt0)),
    VLD(Lrg.VCZ(z, Q, lim, e0, m, P, Q6, e32, I0, N0, n0, d0, inb0, vt0, vc), z, Q, lim, e0, m, P, Q6, e32, I0, N0, n0, d0, inb0, vt0, vc, {==}, hX0))
