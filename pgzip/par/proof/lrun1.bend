# ja_loop and ch_res over a run of regions (PAR-PLAN.md 10, item 2, the
# run's part B; written by gen_lrg.py): from lrg's run RN, the regions of
# its views taken in turn by ja_loop (each step lrs's JST, the flag up by
# lrs2's NHT), ending as ljr1's RUNL, RUNM or RUNE: ch_res takes over the
# jobs of all the run's regions (rjobs), at the key the last one left
# (rkey), and the views after it (rvt) are the rest.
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

# The run's parts
# ---------------

# Exported: the run's size
def RNZ(-K: R4.Km, -out: List<&2, U32>, -z: List<&2, U32>, -Q: Nat, -lim: U32, -e0: Nat, -m: Nat, -P: Nat, -Q6: Nat, -T0: Arr.D.BT, -W0: List<&2, U32>, -G0: List<&2, U32>, -done0: List<&2, U32>, -D0: List<&2, U32>, -kc: U32, -rs0: List<&2, Ljr.Rg>, -vds: List<&2, Lrg.Vd>, r: Lrg.RN<K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, rs0, vds>) -> Nat:
  match r:
    case Lrg.RS{+I, +N, +n, +d, +ok, +k, +inb, +eof, +vs, +stop, +vt, +evd, +x, +ks, +ms, +kk, +hs, +hk, +hW0, +ev, +T, +W, +G, +os, +done1, +D1, +done, +Dz, +cs, +hT, +hr, +hO, +hB, +hat, +ps, +jl, +key, +T2, +hT2, +jr, +es, +xm, +xa, +en}:
      0n
    case Lrg.RX{+I, +N, +n, +d, +ok, +k, +inb, +eof, +vs, +stop, +vt, +evd, +x, +ks, +ms, +kk, +hs, +hk, +hW0, +ev, +T, +W, +G, +os, +done1, +D1, +done, +Dz, +cs, +hT, +hr, +hO, +hB, +hat, +ps, +jl, +key, +T2, +hT2, +jr, +es, +xm, +xa, +hb, +pv}:
      1n+RNZ(K, out, z, Q, lim, e0, m, P, Q6, T2, Lk.lapp(Wo.tk(Q, os), []), Lk.lapp(Wo.dp(Q, os), G), done, Dz, Lfin.xq(x, inb), Con{Ljr.Rg{jl, Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}}, rs0}, vt, pv)

# Exported: the jobs of the run's regions (latest first) on top of acc
def rjobs(-K: R4.Km, -out: List<&2, U32>, -z: List<&2, U32>, -Q: Nat, -lim: U32, -e0: Nat, -m: Nat, -P: Nat, -Q6: Nat, -T0: Arr.D.BT, -W0: List<&2, U32>, -G0: List<&2, U32>, -done0: List<&2, U32>, -D0: List<&2, U32>, -kc: U32, -rs0: List<&2, Ljr.Rg>, -vds: List<&2, Lrg.Vd>, r: Lrg.RN<K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, rs0, vds>, +acc: List<&2, Ljr.Rg>) -> List<&2, Ljr.Rg>:
  match r:
    case Lrg.RS{+I, +N, +n, +d, +ok, +k, +inb, +eof, +vs, +stop, +vt, +evd, +x, +ks, +ms, +kk, +hs, +hk, +hW0, +ev, +T, +W, +G, +os, +done1, +D1, +done, +Dz, +cs, +hT, +hr, +hO, +hB, +hat, +ps, +jl, +key, +T2, +hT2, +jr, +es, +xm, +xa, +en}:
      Con{Ljr.Rg{jl, Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}}, acc}
    case Lrg.RX{+I, +N, +n, +d, +ok, +k, +inb, +eof, +vs, +stop, +vt, +evd, +x, +ks, +ms, +kk, +hs, +hk, +hW0, +ev, +T, +W, +G, +os, +done1, +D1, +done, +Dz, +cs, +hT, +hr, +hO, +hB, +hat, +ps, +jl, +key, +T2, +hT2, +jr, +es, +xm, +xa, +hb, +pv}:
      rjobs(K, out, z, Q, lim, e0, m, P, Q6, T2, Lk.lapp(Wo.tk(Q, os), []), Lk.lapp(Wo.dp(Q, os), G), done, Dz, Lfin.xq(x, inb), Con{Ljr.Rg{jl, Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}}, rs0}, vt, pv, Con{Ljr.Rg{jl, Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}}, acc})

# Exported: the key the run's last region leaves
def rkey(-K: R4.Km, -out: List<&2, U32>, -z: List<&2, U32>, -Q: Nat, -lim: U32, -e0: Nat, -m: Nat, -P: Nat, -Q6: Nat, -T0: Arr.D.BT, -W0: List<&2, U32>, -G0: List<&2, U32>, -done0: List<&2, U32>, -D0: List<&2, U32>, -kc: U32, -rs0: List<&2, Ljr.Rg>, -vds: List<&2, Lrg.Vd>, r: Lrg.RN<K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, rs0, vds>) -> U32:
  match r:
    case Lrg.RS{+I, +N, +n, +d, +ok, +k, +inb, +eof, +vs, +stop, +vt, +evd, +x, +ks, +ms, +kk, +hs, +hk, +hW0, +ev, +T, +W, +G, +os, +done1, +D1, +done, +Dz, +cs, +hT, +hr, +hO, +hB, +hat, +ps, +jl, +key, +T2, +hT2, +jr, +es, +xm, +xa, +en}:
      Lfin.xq(x, inb)
    case Lrg.RX{+I, +N, +n, +d, +ok, +k, +inb, +eof, +vs, +stop, +vt, +evd, +x, +ks, +ms, +kk, +hs, +hk, +hW0, +ev, +T, +W, +G, +os, +done1, +D1, +done, +Dz, +cs, +hT, +hr, +hO, +hB, +hat, +ps, +jl, +key, +T2, +hT2, +jr, +es, +xm, +xa, +hb, +pv}:
      rkey(K, out, z, Q, lim, e0, m, P, Q6, T2, Lk.lapp(Wo.tk(Q, os), []), Lk.lapp(Wo.dp(Q, os), G), done, Dz, Lfin.xq(x, inb), Con{Ljr.Rg{jl, Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}}, rs0}, vt, pv)

# Exported: the views after the run's last region
def rvt(-K: R4.Km, -out: List<&2, U32>, -z: List<&2, U32>, -Q: Nat, -lim: U32, -e0: Nat, -m: Nat, -P: Nat, -Q6: Nat, -T0: Arr.D.BT, -W0: List<&2, U32>, -G0: List<&2, U32>, -done0: List<&2, U32>, -D0: List<&2, U32>, -kc: U32, -rs0: List<&2, Ljr.Rg>, -vds: List<&2, Lrg.Vd>, r: Lrg.RN<K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, rs0, vds>) -> List<&2, Lrg.Vd>:
  match r:
    case Lrg.RS{+I, +N, +n, +d, +ok, +k, +inb, +eof, +vs, +stop, +vt, +evd, +x, +ks, +ms, +kk, +hs, +hk, +hW0, +ev, +T, +W, +G, +os, +done1, +D1, +done, +Dz, +cs, +hT, +hr, +hO, +hB, +hat, +ps, +jl, +key, +T2, +hT2, +jr, +es, +xm, +xa, +en}:
      vt
    case Lrg.RX{+I, +N, +n, +d, +ok, +k, +inb, +eof, +vs, +stop, +vt, +evd, +x, +ks, +ms, +kk, +hs, +hk, +hW0, +ev, +T, +W, +G, +os, +done1, +D1, +done, +Dz, +cs, +hT, +hr, +hO, +hB, +hat, +ps, +jl, +key, +T2, +hT2, +jr, +es, +xm, +xa, +hb, +pv}:
      rvt(K, out, z, Q, lim, e0, m, P, Q6, T2, Lk.lapp(Wo.tk(Q, os), []), Lk.lapp(Wo.dp(Q, os), G), done, Dz, Lfin.xq(x, inb), Con{Ljr.Rg{jl, Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}}, rs0}, vt, pv)

# Exported: the run's last region (its end x, view, chunks, members, key)
def rlh(-K: R4.Km, -out: List<&2, U32>, -z: List<&2, U32>, -Q: Nat, -lim: U32, -e0: Nat, -m: Nat, -P: Nat, -Q6: Nat, -T0: Arr.D.BT, -W0: List<&2, U32>, -G0: List<&2, U32>, -done0: List<&2, U32>, -D0: List<&2, U32>, -kc: U32, -rs0: List<&2, Ljr.Rg>, -vds: List<&2, Lrg.Vd>, r: Lrg.RN<K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, rs0, vds>) -> Ljr.Hr:
  match r:
    case Lrg.RS{+I, +N, +n, +d, +ok, +k, +inb, +eof, +vs, +stop, +vt, +evd, +x, +ks, +ms, +kk, +hs, +hk, +hW0, +ev, +T, +W, +G, +os, +done1, +D1, +done, +Dz, +cs, +hT, +hr, +hO, +hB, +hat, +ps, +jl, +key, +T2, +hT2, +jr, +es, +xm, +xa, +en}:
      Ljr.Hr{x, I, N, n, d, ks, ms, n, inb, eof, vs, kk}
    case Lrg.RX{+I, +N, +n, +d, +ok, +k, +inb, +eof, +vs, +stop, +vt, +evd, +x, +ks, +ms, +kk, +hs, +hk, +hW0, +ev, +T, +W, +G, +os, +done1, +D1, +done, +Dz, +cs, +hT, +hr, +hO, +hB, +hat, +ps, +jl, +key, +T2, +hT2, +jr, +es, +xm, +xa, +hb, +pv}:
      rlh(K, out, z, Q, lim, e0, m, P, Q6, T2, Lk.lapp(Wo.tk(Q, os), []), Lk.lapp(Wo.dp(Q, os), G), done, Dz, Lfin.xq(x, inb), Con{Ljr.Rg{jl, Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}}, rs0}, vt, pv)

# The run in ja_loop and ch_res
# -----------------------------

def RUNB.f(fu: Nat, +K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +Q: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, +T0: Arr.D.BT, +W0: List<&2, U32>, +G0: List<&2, U32>, +done0: List<&2, U32>, +D0: List<&2, U32>, +kc: U32, +rs0: List<&2, Ljr.Rg>, +vds: List<&2, Lrg.Vd>, +r: Lrg.RN<K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, rs0, vds>, +hf: {Nat.is_lt(RNZ(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, rs0, vds, r), fu) == True{} : Bool}, -c: C.Ch, +base: U32, +fuel: Nat, +lc: U32, +e: Nat, +e32: Nat, +h32: {e32 == 32n : Nat}, +hn: {Nat.is_lt(Lj.lnm(Lj.ones(Lh1.rvo(Ljr.acc(rjobs(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, rs0, vds, r, rs0)), []))), 1n+Arr.AR.P2(e32)) == True{} : Bool}) -> {C.ch_res(C.ja_loop(Lrg.vsxs(z, vds, m, e0), C.Ja{Lj.jts(z, Lj.ones(Ljr.acc(rs0))), Arr.AR.toArr(T0), kc, True{}, []}), c, base, fuel, lc, e) == C.cr_of(C.ac_list(Ljr.jalln(z, rjobs(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, rs0, vds, r, rs0), []), C.Cb{c, base}, e, True{}, fuel, lc, rkey(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, rs0, vds, r)), Lrg.vsxs(z, rvt(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, rs0, vds, r), m, e0)) : C.Cr}:
  match fu:
    case 0n:
      Nt.lt0.no({C.ch_res(C.ja_loop(Lrg.vsxs(z, vds, m, e0), C.Ja{Lj.jts(z, Lj.ones(Ljr.acc(rs0))), Arr.AR.toArr(T0), kc, True{}, []}), c, base, fuel, lc, e) == C.cr_of(C.ac_list(Ljr.jalln(z, rjobs(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, rs0, vds, r, rs0), []), C.Cb{c, base}, e, True{}, fuel, lc, rkey(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, rs0, vds, r)), Lrg.vsxs(z, rvt(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, rs0, vds, r), m, e0)) : C.Cr}, RNZ(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, rs0, vds, r), hf)
    case 1n+(+u):
      match r:
        case Lrg.RS{+I, +N, +n, +d, +ok, +k, +inb, +eof, +vs, +stop, +vt, +evd, +x, +ks, +ms, +kk, +hs, +hk, +hW0, +ev, +T, +W, +G, +os, +done1, +D1, +done, +Dz, +cs, +hT, +hr, +hO, +hB, +hat, +ps, +jl, +key, +T2, +hT2, +jr, +es, +xm, +xa, +en}:
          match en:
            case Lrg.EL{+hb}:
              %Equal.sym(List<&2, Lrg.Vd>, vds, Con{Lrg.Vd{I, N, n, d, ok, k, inb, eof, vs, stop}, vt}, evd) : {C.ch_res(C.ja_loop(Lrg.vsxs(z, _, m, e0), C.Ja{Lj.jts(z, Lj.ones(Ljr.acc(rs0))), Arr.AR.toArr(T0), kc, True{}, []}), c, base, fuel, lc, e) == C.cr_of(C.ac_list(Ljr.jalln(z, Con{Ljr.Rg{jl, Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}}, rs0}, []), C.Cb{c, base}, e, True{}, fuel, lc, Lfin.xq(x, inb)), Lrg.vsxs(z, vt, m, e0)) : C.Cr}
              Equal.trans(C.Cr, C.ch_res(C.ja_loop(Lrg.vsxs(z, Con{Lrg.Vd{I, N, n, d, ok, k, inb, eof, vs, stop}, vt}, m, e0), C.Ja{Lj.jts(z, Lj.ones(Ljr.acc(rs0))), Arr.AR.toArr(T0), kc, True{}, []}), c, base, fuel, lc, e), C.ch_res(C.ja_loop(Con{Ljr.hsx(z, Ljr.Hr{x, I, N, n, d, ks, ms, n, inb, eof, vs, kk}), Lrg.vsxs(z, vt, m, e0)}, C.Ja{Lj.jts(z, Lj.ones(Ljr.acc(rs0))), Arr.AR.toArr(T0), kc, True{}, []}), c, base, fuel, lc, e), C.cr_of(C.ac_list(Ljr.jalln(z, Con{Ljr.Rg{jl, Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}}, rs0}, []), C.Cb{c, base}, e, True{}, fuel, lc, Lfin.xq(x, inb)), Lrg.vsxs(z, vt, m, e0)), Equal.cong(C.Sx, C.Cr, s => C.ch_res(C.ja_loop(Con{s, Lrg.vsxs(z, vt, m, e0)}, C.Ja{Lj.jts(z, Lj.ones(Ljr.acc(rs0))), Arr.AR.toArr(T0), kc, True{}, []}), c, base, fuel, lc, e), Lrg.vsx(z, Lrg.Vd{I, N, n, d, ok, k, inb, eof, vs, stop}, m, e0), Ljr.hsx(z, Ljr.Hr{x, I, N, n, d, ks, ms, n, inb, eof, vs, kk}), hs),
                Ljr.RUNL(z, [], rs0, T0, kc, rs0, T0, kc, Ljr.Hr{x, I, N, n, d, ks, ms, n, inb, eof, vs, kk}, Lrg.vsxs(z, vt, m, e0), Ljr.H0{{==}, {==}, {==}, {==}}, jl, Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}, T2, Lfin.xq(x, inb), Equal.trans(C.Ja, C.ja_step(Ljr.hsx(z, Ljr.Hr{x, I, N, n, d, ks, ms, n, inb, eof, vs, kk}), C.Ja{Lj.jts(z, Lj.ones(Ljr.acc(rs0))), Arr.AR.toArr(T0), kc, True{}, []}), C.Ja{Lj.jts(z, Lj.ones(Ljr.acc(Con{Ljr.Rg{jl, Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}}, rs0}))), Arr.AR.toArr(T2), Lfin.xq(x, inb), Lfin.xk(x, z, I, N, d), []}, C.Ja{Lj.jts(z, Lj.ones(Ljr.acc(Con{Ljr.Rg{jl, Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}}, rs0}))), Arr.AR.toArr(T2), Lfin.xq(x, inb), False{}, []}, es, Equal.cong(Bool, C.Ja, b => C.Ja{Lj.jts(z, Lj.ones(Ljr.acc(Con{Ljr.Rg{jl, Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}}, rs0}))), Arr.AR.toArr(T2), Lfin.xq(x, inb), b, []}, Lfin.xk(x, z, I, N, d), False{}, hb)), c, base, fuel, lc, e, e32, h32, hn))
            case Lrg.EM{+hb, +v2, +vt2, +e2, +h}:
              %Equal.sym(List<&2, Lrg.Vd>, vds, Con{Lrg.Vd{I, N, n, d, ok, k, inb, eof, vs, stop}, vt}, evd) : {C.ch_res(C.ja_loop(Lrg.vsxs(z, _, m, e0), C.Ja{Lj.jts(z, Lj.ones(Ljr.acc(rs0))), Arr.AR.toArr(T0), kc, True{}, []}), c, base, fuel, lc, e) == C.cr_of(C.ac_list(Ljr.jalln(z, Con{Ljr.Rg{jl, Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}}, rs0}, []), C.Cb{c, base}, e, True{}, fuel, lc, Lfin.xq(x, inb)), Lrg.vsxs(z, vt, m, e0)) : C.Cr}
              %Equal.sym(List<&2, Lrg.Vd>, vt, Con{v2, vt2}, e2) : {C.ch_res(C.ja_loop(Lrg.vsxs(z, Con{Lrg.Vd{I, N, n, d, ok, k, inb, eof, vs, stop}, _}, m, e0), C.Ja{Lj.jts(z, Lj.ones(Ljr.acc(rs0))), Arr.AR.toArr(T0), kc, True{}, []}), c, base, fuel, lc, e) == C.cr_of(C.ac_list(Ljr.jalln(z, Con{Ljr.Rg{jl, Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}}, rs0}, []), C.Cb{c, base}, e, True{}, fuel, lc, Lfin.xq(x, inb)), Lrg.vsxs(z, _, m, e0)) : C.Cr}
              Equal.trans(C.Cr, C.ch_res(C.ja_loop(Lrg.vsxs(z, Con{Lrg.Vd{I, N, n, d, ok, k, inb, eof, vs, stop}, Con{v2, vt2}}, m, e0), C.Ja{Lj.jts(z, Lj.ones(Ljr.acc(rs0))), Arr.AR.toArr(T0), kc, True{}, []}), c, base, fuel, lc, e), C.ch_res(C.ja_loop(Con{Ljr.hsx(z, Ljr.Hr{x, I, N, n, d, ks, ms, n, inb, eof, vs, kk}), Con{Lrg.vsx(z, v2, m, e0), Lrg.vsxs(z, vt2, m, e0)}}, C.Ja{Lj.jts(z, Lj.ones(Ljr.acc(rs0))), Arr.AR.toArr(T0), kc, True{}, []}), c, base, fuel, lc, e), C.cr_of(C.ac_list(Ljr.jalln(z, Con{Ljr.Rg{jl, Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}}, rs0}, []), C.Cb{c, base}, e, True{}, fuel, lc, Lfin.xq(x, inb)), Con{Lrg.vsx(z, v2, m, e0), Lrg.vsxs(z, vt2, m, e0)}), Equal.cong(C.Sx, C.Cr, s => C.ch_res(C.ja_loop(Con{s, Con{Lrg.vsx(z, v2, m, e0), Lrg.vsxs(z, vt2, m, e0)}}, C.Ja{Lj.jts(z, Lj.ones(Ljr.acc(rs0))), Arr.AR.toArr(T0), kc, True{}, []}), c, base, fuel, lc, e), Lrg.vsx(z, Lrg.Vd{I, N, n, d, ok, k, inb, eof, vs, stop}, m, e0), Ljr.hsx(z, Ljr.Hr{x, I, N, n, d, ks, ms, n, inb, eof, vs, kk}), hs),
                Ljr.RUNM(z, [Ljr.Hr{x, I, N, n, d, ks, ms, n, inb, eof, vs, kk}], rs0, T0, kc, Con{Ljr.Rg{jl, Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}}, rs0}, T2, Lfin.xq(x, inb), Lrg.vsx(z, v2, m, e0), Lrg.vsxs(z, vt2, m, e0), Ljr.H1{Ljr.Hr{x, I, N, n, d, ks, ms, n, inb, eof, vs, kk}, [], jl, Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}, T2, Lfin.xq(x, inb), {==}, Lrs2.NHT(z, x, I, N, n, d, ks, ms, n, inb, eof, vs, kk, kc, rs0, T0, jl, T, key, T2, hb, es), Ljr.H0{{==}, {==}, {==}, {==}}}, h, c, base, fuel, lc, e, e32, h32, hn))
            case Lrg.EE{+hb, +e2}:
              %Equal.sym(List<&2, Lrg.Vd>, vds, Con{Lrg.Vd{I, N, n, d, ok, k, inb, eof, vs, stop}, vt}, evd) : {C.ch_res(C.ja_loop(Lrg.vsxs(z, _, m, e0), C.Ja{Lj.jts(z, Lj.ones(Ljr.acc(rs0))), Arr.AR.toArr(T0), kc, True{}, []}), c, base, fuel, lc, e) == C.cr_of(C.ac_list(Ljr.jalln(z, Con{Ljr.Rg{jl, Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}}, rs0}, []), C.Cb{c, base}, e, True{}, fuel, lc, Lfin.xq(x, inb)), Lrg.vsxs(z, vt, m, e0)) : C.Cr}
              %Equal.sym(List<&2, Lrg.Vd>, vt, [], e2) : {C.ch_res(C.ja_loop(Lrg.vsxs(z, Con{Lrg.Vd{I, N, n, d, ok, k, inb, eof, vs, stop}, _}, m, e0), C.Ja{Lj.jts(z, Lj.ones(Ljr.acc(rs0))), Arr.AR.toArr(T0), kc, True{}, []}), c, base, fuel, lc, e) == C.cr_of(C.ac_list(Ljr.jalln(z, Con{Ljr.Rg{jl, Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}}, rs0}, []), C.Cb{c, base}, e, True{}, fuel, lc, Lfin.xq(x, inb)), Lrg.vsxs(z, _, m, e0)) : C.Cr}
              Equal.trans(C.Cr, C.ch_res(C.ja_loop(Lrg.vsxs(z, Con{Lrg.Vd{I, N, n, d, ok, k, inb, eof, vs, stop}, []}, m, e0), C.Ja{Lj.jts(z, Lj.ones(Ljr.acc(rs0))), Arr.AR.toArr(T0), kc, True{}, []}), c, base, fuel, lc, e), C.ch_res(C.ja_loop(Con{Ljr.hsx(z, Ljr.Hr{x, I, N, n, d, ks, ms, n, inb, eof, vs, kk}), []}, C.Ja{Lj.jts(z, Lj.ones(Ljr.acc(rs0))), Arr.AR.toArr(T0), kc, True{}, []}), c, base, fuel, lc, e), C.cr_of(C.ac_list(Ljr.jalln(z, Con{Ljr.Rg{jl, Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}}, rs0}, []), C.Cb{c, base}, e, True{}, fuel, lc, Lfin.xq(x, inb)), []), Equal.cong(C.Sx, C.Cr, s => C.ch_res(C.ja_loop(Con{s, []}, C.Ja{Lj.jts(z, Lj.ones(Ljr.acc(rs0))), Arr.AR.toArr(T0), kc, True{}, []}), c, base, fuel, lc, e), Lrg.vsx(z, Lrg.Vd{I, N, n, d, ok, k, inb, eof, vs, stop}, m, e0), Ljr.hsx(z, Ljr.Hr{x, I, N, n, d, ks, ms, n, inb, eof, vs, kk}), hs),
                Ljr.RUNE(z, [Ljr.Hr{x, I, N, n, d, ks, ms, n, inb, eof, vs, kk}], rs0, T0, kc, Con{Ljr.Rg{jl, Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}}, rs0}, T2, Lfin.xq(x, inb), Ljr.H1{Ljr.Hr{x, I, N, n, d, ks, ms, n, inb, eof, vs, kk}, [], jl, Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}, T2, Lfin.xq(x, inb), {==}, Lrs2.NHT(z, x, I, N, n, d, ks, ms, n, inb, eof, vs, kk, kc, rs0, T0, jl, T, key, T2, hb, es), Ljr.H0{{==}, {==}, {==}, {==}}}, c, base, fuel, lc, e, e32, h32, hn))
        case Lrg.RX{+I, +N, +n, +d, +ok, +k, +inb, +eof, +vs, +stop, +vt, +evd, +x, +ks, +ms, +kk, +hs, +hk, +hW0, +ev, +T, +W, +G, +os, +done1, +D1, +done, +Dz, +cs, +hT, +hr, +hO, +hB, +hat, +ps, +jl, +key, +T2, +hT2, +jr, +es, +xm, +xa, +hb, +pv}:
          %Equal.sym(List<&2, Lrg.Vd>, vds, Con{Lrg.Vd{I, N, n, d, ok, k, inb, eof, vs, stop}, vt}, evd) : {C.ch_res(C.ja_loop(Lrg.vsxs(z, _, m, e0), C.Ja{Lj.jts(z, Lj.ones(Ljr.acc(rs0))), Arr.AR.toArr(T0), kc, True{}, []}), c, base, fuel, lc, e) == C.cr_of(C.ac_list(Ljr.jalln(z, rjobs(K, out, z, Q, lim, e0, m, P, Q6, T2, Lk.lapp(Wo.tk(Q, os), []), Lk.lapp(Wo.dp(Q, os), G), done, Dz, Lfin.xq(x, inb), Con{Ljr.Rg{jl, Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}}, rs0}, vt, pv, Con{Ljr.Rg{jl, Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}}, rs0}), []), C.Cb{c, base}, e, True{}, fuel, lc, rkey(K, out, z, Q, lim, e0, m, P, Q6, T2, Lk.lapp(Wo.tk(Q, os), []), Lk.lapp(Wo.dp(Q, os), G), done, Dz, Lfin.xq(x, inb), Con{Ljr.Rg{jl, Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}}, rs0}, vt, pv)), Lrg.vsxs(z, rvt(K, out, z, Q, lim, e0, m, P, Q6, T2, Lk.lapp(Wo.tk(Q, os), []), Lk.lapp(Wo.dp(Q, os), G), done, Dz, Lfin.xq(x, inb), Con{Ljr.Rg{jl, Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}}, rs0}, vt, pv), m, e0)) : C.Cr}
          Equal.trans(C.Cr, C.ch_res(C.ja_loop(Lrg.vsxs(z, Con{Lrg.Vd{I, N, n, d, ok, k, inb, eof, vs, stop}, vt}, m, e0), C.Ja{Lj.jts(z, Lj.ones(Ljr.acc(rs0))), Arr.AR.toArr(T0), kc, True{}, []}), c, base, fuel, lc, e), C.ch_res(C.ja_loop(Lrg.vsxs(z, vt, m, e0), C.Ja{Lj.jts(z, Lj.ones(Ljr.acc(Con{Ljr.Rg{jl, Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}}, rs0}))), Arr.AR.toArr(T2), Lfin.xq(x, inb), True{}, []}), c, base, fuel, lc, e), C.cr_of(C.ac_list(Ljr.jalln(z, rjobs(K, out, z, Q, lim, e0, m, P, Q6, T2, Lk.lapp(Wo.tk(Q, os), []), Lk.lapp(Wo.dp(Q, os), G), done, Dz, Lfin.xq(x, inb), Con{Ljr.Rg{jl, Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}}, rs0}, vt, pv, Con{Ljr.Rg{jl, Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}}, rs0}), []), C.Cb{c, base}, e, True{}, fuel, lc, rkey(K, out, z, Q, lim, e0, m, P, Q6, T2, Lk.lapp(Wo.tk(Q, os), []), Lk.lapp(Wo.dp(Q, os), G), done, Dz, Lfin.xq(x, inb), Con{Ljr.Rg{jl, Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}}, rs0}, vt, pv)), Lrg.vsxs(z, rvt(K, out, z, Q, lim, e0, m, P, Q6, T2, Lk.lapp(Wo.tk(Q, os), []), Lk.lapp(Wo.dp(Q, os), G), done, Dz, Lfin.xq(x, inb), Con{Ljr.Rg{jl, Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}}, rs0}, vt, pv), m, e0)),
            Equal.cong(C.Ja, C.Cr, a => C.ch_res(C.ja_loop(Lrg.vsxs(z, vt, m, e0), a), c, base, fuel, lc, e), C.ja_step(Lrg.vsx(z, Lrg.Vd{I, N, n, d, ok, k, inb, eof, vs, stop}, m, e0), C.Ja{Lj.jts(z, Lj.ones(Ljr.acc(rs0))), Arr.AR.toArr(T0), kc, True{}, []}), C.Ja{Lj.jts(z, Lj.ones(Ljr.acc(Con{Ljr.Rg{jl, Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}}, rs0}))), Arr.AR.toArr(T2), Lfin.xq(x, inb), True{}, []}, Equal.trans(C.Ja, C.ja_step(Lrg.vsx(z, Lrg.Vd{I, N, n, d, ok, k, inb, eof, vs, stop}, m, e0), C.Ja{Lj.jts(z, Lj.ones(Ljr.acc(rs0))), Arr.AR.toArr(T0), kc, True{}, []}), C.ja_step(Ljr.hsx(z, Ljr.Hr{x, I, N, n, d, ks, ms, n, inb, eof, vs, kk}), C.Ja{Lj.jts(z, Lj.ones(Ljr.acc(rs0))), Arr.AR.toArr(T0), kc, True{}, []}), C.Ja{Lj.jts(z, Lj.ones(Ljr.acc(Con{Ljr.Rg{jl, Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}}, rs0}))), Arr.AR.toArr(T2), Lfin.xq(x, inb), True{}, []}, Equal.cong(C.Sx, C.Ja, s => C.ja_step(s, C.Ja{Lj.jts(z, Lj.ones(Ljr.acc(rs0))), Arr.AR.toArr(T0), kc, True{}, []}), Lrg.vsx(z, Lrg.Vd{I, N, n, d, ok, k, inb, eof, vs, stop}, m, e0), Ljr.hsx(z, Ljr.Hr{x, I, N, n, d, ks, ms, n, inb, eof, vs, kk}), hs), Lrs2.NHT(z, x, I, N, n, d, ks, ms, n, inb, eof, vs, kk, kc, rs0, T0, jl, T, key, T2, hb, es))),
            RUNB.f(u, K, out, z, Q, lim, e0, m, P, Q6, T2, Lk.lapp(Wo.tk(Q, os), []), Lk.lapp(Wo.dp(Q, os), G), done, Dz, Lfin.xq(x, inb), Con{Ljr.Rg{jl, Lj.JX{x, T, ms, key, I, N, n, d, inb, eof, vs}}, rs0}, vt, pv, hf, c, base, fuel, lc, e, e32, h32, hn))

# Exported: ch_res after ja_loop over the run's views is ac_list over the
# jobs of its regions, at the key the last one left, the views after it
# the rest (the job count below 2^32: hn)
def RUNB(+K: R4.Km, +out: List<&2, U32>, +z: List<&2, U32>, +Q: Nat, +lim: U32, +e0: Nat, +m: Nat, +P: Nat, +Q6: Nat, +T0: Arr.D.BT, +W0: List<&2, U32>, +G0: List<&2, U32>, +done0: List<&2, U32>, +D0: List<&2, U32>, +kc: U32, +rs0: List<&2, Ljr.Rg>, +vds: List<&2, Lrg.Vd>, +r: Lrg.RN<K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, rs0, vds>, -c: C.Ch, +base: U32, +fuel: Nat, +lc: U32, +e: Nat, +e32: Nat, +h32: {e32 == 32n : Nat}, +hn: {Nat.is_lt(Lj.lnm(Lj.ones(Lh1.rvo(Ljr.acc(rjobs(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, rs0, vds, r, rs0)), []))), 1n+Arr.AR.P2(e32)) == True{} : Bool}) -> {C.ch_res(C.ja_loop(Lrg.vsxs(z, vds, m, e0), C.Ja{Lj.jts(z, Lj.ones(Ljr.acc(rs0))), Arr.AR.toArr(T0), kc, True{}, []}), c, base, fuel, lc, e) == C.cr_of(C.ac_list(Ljr.jalln(z, rjobs(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, rs0, vds, r, rs0), []), C.Cb{c, base}, e, True{}, fuel, lc, rkey(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, rs0, vds, r)), Lrg.vsxs(z, rvt(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, rs0, vds, r), m, e0)) : C.Cr}:
  RUNB.f(1n+RNZ(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, rs0, vds, r), K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, rs0, vds, r, Nt.lt.self(RNZ(K, out, z, Q, lim, e0, m, P, Q6, T0, W0, G0, done0, D0, kc, rs0, vds, r)), c, base, fuel, lc, e, e32, h32, hn)
