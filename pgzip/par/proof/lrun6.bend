# A run's jobs counted (PAR-PLAN.md 10, the rest's item 2: the job count
# hn; written by gen_lrg.py): each region of a run adds at most 6 jobs
# (lhn2's RJ6: at most 5 chunks, one job each, and its end), so the run's
# regions' jobs are at most b6(RNZ(r)) (RJS); with lrun5's RNB they stay
# within 2^32 (HN, lrun3's and lrun4's hn).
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
import ./lhn2.bend as Hn2
import ./lrun5.bend as Lrn5

# The run's jobs
# --------------

# Exported: a run's regions add at most 6 jobs each to those of rsc, a
# live copy of the run's rs0 (T0c, kcc: of T0, kc; the indices stay
# erased so that the run itself is the shrinking argument)
def RJS(-K: R4.Km, -out: List<&2, U32>, +z: List<&2, U32>, -Q: Nat, -lim: U32, +e0: Nat, +m: Nat, -P: Nat, -Q6: Nat, -T0: Arr.D.BT, -W0: List<&2, U32>, -G0: List<&2, U32>, -done0: List<&2, U32>, -D0: List<&2, U32>, -kc: U32, -rs0: List<&2, Ljr.Rg>, -vds: List<&2, Lrg.Vd>, r: Lrg.RN<K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, rs0, vds>, +rsc: List<&2, Ljr.Rg>, +qr: {rsc == rs0 : List<&2, Ljr.Rg>}, +T0c: Arr.D.BT, +qt: {T0c == T0 : Arr.D.BT}, +kcc: U32, +qk: {kcc == kc : U32}) -> {Nat.is_lt(Hn2.jr(Lrn1.rjobs(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, rs0, vds, r, rsc)), 1n+Nat.add(Hn3.b6(Lrn1.RNZ(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, rs0, vds, r)), Hn2.jr(rsc))) == True{} : Bool}:
  match r:
    case Lrg.RS{+I, +N, +n, +d, +ok, +k, +inb, +eof, +vs, +stop, +vt, +evd, +x, +ks, +ms, +kk, +hs, +hk, +hW0, +ev, +T, +W, +G, +os, +done1, +D1, +done, +Dz, +cs, +hT, +hr, +hO, +hB, +hat, +ps, +jl, +key, +T2, +hT2, +jr, +es, +xm, +xa, +en}:
      Hn2.RJ6(z, Lrg.Vd{I, N, n, d, ok, k, inb, eof, vs, stop}, m, e0, Ljr.Hr{x, I, N, n, d, ks, ms, n, inb, eof, vs, kk}, hs, rsc, T0c, kcc, jl, Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}, T2, Lfin.xq(x, inb), Lfin.xk(x, z, I, N, d), Hn2.TES(z, Ljr.Hr{x, I, N, n, d, ks, ms, n, inb, eof, vs, kk}, rs0, T0, kc, rsc, qr, T0c, qt, kcc, qk, jl, Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}, T2, Lfin.xq(x, inb), Lfin.xk(x, z, I, N, d), es))
    case Lrg.RX{+I, +N, +n, +d, +ok, +k, +inb, +eof, +vs, +stop, +vt, +evd, +x, +ks, +ms, +kk, +hs, +hk, +hW0, +ev, +T, +W, +G, +os, +done1, +D1, +done, +Dz, +cs, +hT, +hr, +hO, +hB, +hat, +ps, +jl, +key, +T2, +hT2, +jr, +es, +xm, +xa, +hb, +pv}:
      Hn2.RJX(Lrn1.RNZ(K, out, z, Q, lim, e0, m, P, Q6, T2, Lk.lapp(Wo.tk(Q, os), []), Lk.lapp(Wo.dp(Q, os), G), done, Dz, Lfin.xq(x, inb), Con{Ljr.Rg{jl, Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}}, rs0}, vt, pv), Hn2.jr(rsc), Hn2.jr(Con{Ljr.Rg{jl, Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}}, rsc}), Hn2.jr(Lrn1.rjobs(K, out, z, Q, lim, e0, m, P, Q6, T2, Lk.lapp(Wo.tk(Q, os), []), Lk.lapp(Wo.dp(Q, os), G), done, Dz, Lfin.xq(x, inb), Con{Ljr.Rg{jl, Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}}, rs0}, vt, pv, Con{Ljr.Rg{jl, Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}}, rsc})),
        RJS(K, out, z, Q, lim, e0, m, P, Q6, T2, Lk.lapp(Wo.tk(Q, os), []), Lk.lapp(Wo.dp(Q, os), G), done, Dz, Lfin.xq(x, inb), Con{Ljr.Rg{jl, Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}}, rs0}, vt, pv, Con{Ljr.Rg{jl, Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}}, rsc}, Equal.cong(List<&2, Ljr.Rg>, List<&2, Ljr.Rg>, l => Con{Ljr.Rg{jl, Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}}, l}, rsc, rs0, qr), T2, {==}, Lfin.xq(x, inb), {==}),
        Hn2.RJ6(z, Lrg.Vd{I, N, n, d, ok, k, inb, eof, vs, stop}, m, e0, Ljr.Hr{x, I, N, n, d, ks, ms, n, inb, eof, vs, kk}, hs, rsc, T0c, kcc, jl, Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}, T2, Lfin.xq(x, inb), Lfin.xk(x, z, I, N, d), Hn2.TES(z, Ljr.Hr{x, I, N, n, d, ks, ms, n, inb, eof, vs, kk}, rs0, T0, kc, rsc, qr, T0c, qt, kcc, qk, jl, Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}, T2, Lfin.xq(x, inb), Lfin.xk(x, z, I, N, d), es)))

def HNB(+A: Nat, +B: Nat, +U: Nat, +h1: {Nat.is_lt(A, 1n+Nat.add(B, 0n)) == True{} : Bool}, +h2: {Nat.is_lt(B, 1n+U) == True{} : Bool}) -> {Nat.is_lt(A, 1n+U) == True{} : Bool}:
  Nt.le.trans(A, B, U, (%Arr.C4.Nat.add_zero(B) : {Nat.is_lt(A, 1n+_) == True{} : Bool}; h1), h2)

# Exported: lrun3's (and lrun4's) hn, from the first view's facts (as
# lrun5's RNB)
def HN(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +Q: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, +T0: Arr.D.BT, +W0: List<&2, U32>, +G0: List<&2, U32>, +done0: List<&2, U32>, +D0: List<&2, U32>, +kc: U32, +vds: List<&2, Lrg.Vd>, +r: Lrg.RN<K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds>, +e32: Nat, +h32e: {e32 == 32n : Nat}, +I0: Nat, +N0: Nat, +n0: U32, +d0: Nat, +ok0: Bool, +k0: U32, +inb0: U32, +eof0: Bool, +vs0: U32, +stop0: U32, +vt0: List<&2, Lrg.Vd>,
    +ev: {vds == Con{Lrg.Vd{I0, N0, n0, d0, ok0, k0, inb0, eof0, vs0, stop0}, vt0} : List<&2, Lrg.Vd>}, +vc: Lrg.VC<z, Q, lim, e0, m, P, Q6, e32, I0, N0, n0, d0, inb0, vt0>,
    +hX0: {Nat.is_lt(Rd.e8(U32.to_nat(inb0)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool})
    -> {Nat.is_lt(Lj.lnm(Lj.ones(Lh1.rvo(Ljr.acc(Lrn1.rjobs(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r, [])), []))), 1n+Arr.AR.P2(e32)) == True{} : Bool}:
  Hn2.RWL(Hn2.jr(Lrn1.rjobs(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r, [])), Lj.lnm(Lj.ones(Lh1.rvo(Ljr.acc(Lrn1.rjobs(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r, [])), []))), 1n+Arr.AR.P2(e32),
    Equal.sym(Nat, Lj.lnm(Lj.ones(Lh1.rvo(Ljr.acc(Lrn1.rjobs(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r, [])), []))), Hn2.jr(Lrn1.rjobs(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r, [])), Hn2.ONR0(Ljr.acc(Lrn1.rjobs(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r, [])))),
    HNB(Hn2.jr(Lrn1.rjobs(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r, [])), Hn3.b6(Lrn1.RNZ(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r)), Arr.AR.P2(e32), RJS(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, [], vds, r, [], {==}, T0, {==}, kc, {==}),
      Lrn5.RNB(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, vds, r, e32, h32e, I0, N0, n0, d0, ok0, k0, inb0, eof0, vs0, stop0, vt0, ev, vc, hX0)))
