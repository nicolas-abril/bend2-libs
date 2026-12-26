# The Drive walk with every fact at once (PAR-PLAN.md 11 / 12, xpb 61; no
# law). Written by gen_ljn.py. ldrv's IV (lbt2's starts), lrq's SPQ (the
# batches read) and lrz's SPI (the chain's run invariant) are each kept by
# lemmas that match run.bend's runtime values (Pw, Pz, run's and run_b's
# results), which are linear: one recursion over a Drive can use each once
# per node. Here each matching point matches once and gives the three facts:
# lbt2 / lrq share one match of run's result (MOREJ, LASTJ, NXBJ), lrz's
# lemmas take the pieces erased or are the one relevant user, and at a
# batch's last read run_b's batch and tree are pinned to the values the
# phase records (PIN: lrz's RQ), so lbt2 / lrq get their own copy. JWALK:
# a Drive with all three at every node (JC); JSTART from Dv.begin. The
# global facts (GL) come from the top: the member's MSOUND fact ch, the
# input bounds, the chain's constants.
import Base
import ../../../deflate/deflate.bend as D
import ../../../deflate/window.bend as W
import ../../../deflate/proof/spec.bend as Sq
import ../../../deflate/proof/reader.bend as Rd
import ../../../gzip-frame/reader.bend as Rr
import ../../../gzip-frame/proof/gs4.bend as R4
import ../../../byte-words/lists.bend as BL
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/nat.bend as Nt
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/packed.bend as Pk
import ../../plan.bend as Pl
import ../chain.bend as C
import ../run.bend as Rn
import ../drive.bend as Dv
import ./lround.bend as Lr
import ./lplace.bend as Lp
import ./lrg.bend as Lrg
import ./lvw1.bend as Lw1
import ./lvw2.bend as Lw2
import ./lvw3.bend as Lw3
import ./lvw4.bend as Lw4
import ./lrq.bend as Lrq
import ./lbt.bend as Lb
import ./lbt2.bend as Lb2
import ./lrz.bend as Lrz
import ./lbe.bend as Lbe
import ./lfc.bend as Lfc
import ./lnd.bend as Lnd
import ./ldrv.bend as Ldv
import ../../../deflate/proof/stream.bend as St
import ../../../deflate/proof/wstep.bend as Ws
import ./lpre.bend as Lpre

# The global facts
# ----------------

# Exported: what the walk takes from the top (S: the input's size, C: a
# region's most bytes; ch: the member's MSOUND fact)
type GL<-z: List<&2, U32>, -K: R4.Km, -out: List<&2, U32>, -e: Nat, -lim: U32, -e32: Nat, -S: Nat, -C: Nat> is Data:
  GL{hk: {R4.isok(K) == True{} : Bool}, e15: Nat, h15: {e15 == 15n : Nat}, hQ: {Sq.p2(e15) == Sq.p2(15n) : Nat}, pq: U32, hp: {U32.to_nat(pq) == Sq.p2(15n) : Nat}, hp32: {pq == 32768 : U32},
    h32e: {e32 == 32n : Nat}, he: {e == Rn.depth() : Nat}, hlim: {lim == Rn.lim() : U32}, hz: {Nat.is_lt(Rd.e8(Pk.lenn(z)), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    Pc: Nat, vv: Nat, cfx: Lr.CF(Pc, e, lim, Sq.p2(15n)), hv: {Nat.is_lt(2n+vv, 32n) == True{} : Bool}, hzv: {Nat.is_lt(Pk.lenn(z), Arr.AR.P2(vv)) == True{} : Bool}, hLL: {U32.is_lt(lim, C.pl_lim(17n)) == False{} : Bool},
    ch: R4.CH(K, True{}, z, out), e31: Nat, h31: {e31 == 31n : Nat}, hC: {C == U32.to_nat(524288) : Nat},
    hW: {Nat.is_lt(Nat.add(S, Nat.add(Nat.add(S, C), Nat.add(Nat.add(S, C), Nat.add(S, C)))), 1n+Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}}

# the look's bound from the settings' look (U32 compare, no unary 130048)
def HLK(+cf: Rn.Cf, +hl: {Rn.cf_look(cf) == 130048 : U32}) -> {Nat.is_lt(1027n, 1n+U32.to_nat(Rn.cf_look(cf))) == True{} : Bool}:
  Nt.lt.succ(1027n, U32.to_nat(Rn.cf_look(cf)), Nt.u.lt(1027, Rn.cf_look(cf), (%Equal.sym(U32, Rn.cf_look(cf), 130048, hl) : {U32.is_lt(1027, _) == True{} : Bool}; {==})))

def snil(l: List<&1, C.Sx>) -> Bool:
  match l:
    case Nil{}:
      True{}
    case Con{x, r}:
      False{}

def CNIL(-x: C.Sx, -tl: List<&1, C.Sx>, +h: {Con{x, tl} == [] : List<&1, C.Sx>}) -> {False{} == True{} : Bool}:
  Equal.cong(List<&1, C.Sx>, Bool, l => snil(l), Con{x, tl}, [], h)

# lbt2 and lrq at one match
# ------------------------

def MOREJ(+cf: Rn.Cf, r: C.Cr, -b: Rn.Bt, -l: Rn.Lp, +t16: Nat, +P: Nat, +P2: Nat, +P3: Nat, +S: Nat, +z: List<&2, U32>,
    +hz: Lb2.PZP(Rn.Pz{C.start(4n), [], b, l, cf, t16}, P, P2, P3, S), +hq: Lrq.PQ(b, cf, z))
    -> Sigma<&2, &2, Lb2.NXP(Rn.more(r, b, l, cf, t16), P, P2, P3, S), _ => Lrq.NXQ(Rn.more(r, b, l, cf, t16), z)>:
  match r:
    case C.Cr{c, +base, rest, h}:
      match c:
        case C.Ch{rd, +em, out}:
          match rd:
            case Rr.Rd{zr, +crc, +cnt, +tot, +from, at, +eof, st}:
              (hz, hq)

def LASTJ(+cf: Rn.Cf, c: C.Cb, -b: Rn.Bt, -l: Rn.Lp, +t16: Nat, +P: Nat, +P2: Nat, +P3: Nat, +S: Nat, +z: List<&2, U32>,
    +hz: Lb2.PZP(Rn.Pz{C.start(4n), [], b, l, cf, t16}, P, P2, P3, S), +hq: Lrq.PQ(b, cf, z))
    -> Sigma<&2, &2, Lb2.NXP(Rn.last(c, b, l, cf, t16), P, P2, P3, S), _ => Lrq.NXQ(Rn.last(c, b, l, cf, t16), z)>:
  match c:
    case C.Cb{ch, +base}:
      match ch:
        case C.Ch{rd, +em, xs}:
          match rd:
            case Rr.Rd{zr, +crc, +cnt, +tot, +from, at, +eof, st}:
              match zr:
                case W.Wz{br, out, +pos, ph, last}:
                  (hz, hq)
def NXTJ(+cf: Rn.Cf, r1: C.Cb & U32, n: List<&1, C.Sx> & Pl.Found, -rest: List<&1, C.Sx>, +t16: Nat, +st: Pl.PSt, +spec: Bool, +p: U32, +p2: U32, +tot0: U32, +spec2: Bool, +p3: U32, +spec3: Bool, +p4: U32, -t3: C.Rt,
    +P2: Nat, +P3: Nat, +P4: Nat, +S: Nat, +hS: {U32.to_nat(Rn.cf_size(cf)) == S : Nat}, +h2: {U32.to_nat(p2) == P2 : Nat}, +h3: {U32.to_nat(p3) == P3 : Nat}, +h4: {U32.to_nat(p4) == P4 : Nat},
    +z: List<&2, U32>, +hl: {Rn.cf_look(cf) == 130048 : U32},
    +hx: Lrq.XQ<Lw3.fsl(n), z, spec2, Rn.cf_size(cf), Rn.cf_look(cf), Rn.cf_k(cf), p2, p3>, +ht: Lrq.TQ<t3, z, spec3, Rn.cf_size(cf), Rn.cf_look(cf), Rn.cf_k(cf), p3, p4>)
    -> Sigma<&2, &2, Lb2.NXP(Rn.nx_tot(r1, n, rest, cf, t16, st, spec, p, p2, tot0, spec2, p3, spec3, p4, t3), P2, P3, P4, S), _ => Lrq.NXQ(Rn.nx_tot(r1, n, rest, cf, t16, st, spec, p, p2, tot0, spec2, p3, spec3, p4, t3), z)>:
  match r1:
    case (cb, +tot):
      match cb:
        case C.Cb{ch, +base}:
          match ch:
            case C.Ch{rd, +em, out}:
              match n:
                case (xs, +fd):
                  ((hS, (h2, (h3, h4))), (hl, (hx, ht)))

def NXBJ(+cf: Rn.Cf, r: C.Cr & C.St, +t16: Nat, +st: Pl.PSt, +spec: Bool, +p: U32, +p2: U32, +tot0: U32, +spec2: Bool, +p3: U32, +spec3: Bool, +p4: U32, -t3: C.Rt,
    +P2: Nat, +P3: Nat, +P4: Nat, +S: Nat, +hS: {U32.to_nat(Rn.cf_size(cf)) == S : Nat}, +h2: {U32.to_nat(p2) == P2 : Nat}, +h3: {U32.to_nat(p3) == P3 : Nat}, +h4: {U32.to_nat(p4) == P4 : Nat},
    +z: List<&2, U32>, +hl: {Rn.cf_look(cf) == 130048 : U32},
    +hx: Lrq.XQ<Lw3.fsl(Rn.found(C.st_list(Lrq.snd2(r), []), 0n, 0n, [])), z, spec2, Rn.cf_size(cf), Rn.cf_look(cf), Rn.cf_k(cf), p2, p3>, +ht: Lrq.TQ<t3, z, spec3, Rn.cf_size(cf), Rn.cf_look(cf), Rn.cf_k(cf), p3, p4>)
    -> Sigma<&2, &2, Lb2.NXP(Rn.nx_both(r, cf, t16, st, spec, p, p2, tot0, spec2, p3, spec3, p4, t3), P2, P3, P4, S), _ => Lrq.NXQ(Rn.nx_both(r, cf, t16, st, spec, p, p2, tot0, spec2, p3, spec3, p4, t3), z)>:
  match r:
    case (cr, tt):
      match cr:
        case C.Cr{c, +base, rest, h}:
          NXTJ(cf, Rn.total(C.Cb{c, base}), Rn.found(C.st_list(tt, []), 0n, 0n, []), rest, t16, st, spec, p, p2, tot0, spec2, p3, spec3, p4, t3, P2, P3, P4, S, hS, h2, h3, h4, z, hl, hx, ht)

# lrq's go with the batch's parts given (no match on the record)
def GOQE(+cf: Rn.Cf, +spec: Bool, +p: U32, +p2: U32, -xs: List<&1, C.Sx>, +fd: Pl.Found, +spec2: Bool, +p3: U32, -t: C.Rt, s: Pl.Step, -c: C.Cb, +t16: Nat, +tot0: U32, +z: List<&2, U32>,
    +hb: Lrq.PQ(Rn.Bt{spec, p, p2, xs, fd, spec2, p3, t}, cf, z)) -> Lrq.SPQ(Rn.go(Rn.Bt{spec, p, p2, xs, fd, spec2, p3, t}, s, c, cf, t16, tot0), z):
  match s:
    case Pl.Step{+bt, +st}:
      +cs = Rn.cs_of(t16, bt)
      +NR = Rn.nreg(Rn.cf_size(cf), cs, Rn.cf_k(cf))
      +e = Lb2.PRE(NR, Lb.NR.lo(Rn.cf_size(cf), cs, Rn.cf_k(cf)))
      Lrq.ASKDQ(NR, c, spec, p, p2, xs, fd, spec2, p3, t, st, tot0, cf, t16, Pl.Batch.spec(bt) && U32.is_lt(p3, Rn.cf_size(cf)), cs, z, Nat.sub(NR, 1n), e, e, hb, Lw4.CSB(t16, bt))

# The batch's last read: run_b's batch and tree pinned
# -----------------------------------------------------

# the batch the chain goes through (X) and the tree read (T) as the phase
# records them
def PIN(-c: C.Cb, +bspec: Bool, +bp: U32, +bp2: U32, -xs: List<&1, C.Sx>, -t: C.Rt, +bspec2: Bool, +bp3: U32, +cf: Rn.Cf, +Wt: List<&2, U32>, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat,
    +hq: Sigma<&2, &2, Lrz.GF(cf, z), _ => Lrz.RQ<c, [], xs, t, bspec, bp, bp2, bspec2, bp3, cf, Wt, z, K, out, e, lim, e32>>)
    -> Sigma<&1, &1, List<&1, C.Sx>, X => Sigma<&1, &1, C.Rt, T => Sigma<&2, &2, {xs == X : List<&1, C.Sx>}, _ => {t == T : C.Rt}>>>:
  match hq:
    case (+gf, +rq):
      match rq:
        case Lrz.QA{+ec, +er, +ex, +et, +h0, +h1, +h2, +ew}:
          ([], (Lrq.t0(), (ex, et)))
        case Lrz.QB{+ec, +er, +ex, +h0, +h1, +tb, +ew}:
          match tb:
            case Lrz.TF{+cs2, +cr2, +ht, +he2}:
              (Lrq.dec(Lrq.t0()), (Rn.rt_tree(32n, Lw3.rtq(z, bspec2, Rn.cf_size(cf), Rn.cf_look(cf), cs2, 17n, Lw3.bps(Rn.nreg(Rn.cf_size(cf), cs2, Rn.cf_k(cf)), cs2, bp2))), (ex, ht)))
        case Lrz.QC{+ec, +er, +h0, +xb, +tb, +ew}:
          match xb:
            case Lrz.XF{+cs, +cr, +hx, +he1}:
              match tb:
                case Lrz.TF{+cs2, +cr2, +ht, +he2}:
                  (Lrg.vsxs(z, Lw2.bvs(Lw2.kys(Rn.nreg(Rn.cf_size(cf), cs, Rn.cf_k(cf)), z, bspec, Rn.cf_size(cf), Rn.cf_look(cf), cs, bp, 17n), bspec, Rn.cf_size(cf), Rn.cf_look(cf), cs, bp, 17n), 16384n, C.E0()),
                    (Rn.rt_tree(32n, Lw3.rtq(z, bspec2, Rn.cf_size(cf), Rn.cf_look(cf), cs2, 17n, Lw3.bps(Rn.nreg(Rn.cf_size(cf), cs2, Rn.cf_k(cf)), cs2, bp2))), (hx, ht)))
        case Lrz.QD{+w, +j, +d, +I, +N, +n, +eof, +Pq, +v, +base, +stop, +G, +m, +son, +vds, +Jall, +B, +Tq, +ec, +er, +cri, +hB0, +nv, +xb, +tb}:
          match xb:
            case Lrz.XF{+cs, +cr, +hx, +he1}:
              match tb:
                case Lrz.TF{+cs2, +cr2, +ht, +he2}:
                  (Lrg.vsxs(z, Lw2.bvs(Lw2.kys(Rn.nreg(Rn.cf_size(cf), cs, Rn.cf_k(cf)), z, bspec, Rn.cf_size(cf), Rn.cf_look(cf), cs, bp, 17n), bspec, Rn.cf_size(cf), Rn.cf_look(cf), cs, bp, 17n), 16384n, C.E0()),
                    (Rn.rt_tree(32n, Lw3.rtq(z, bspec2, Rn.cf_size(cf), Rn.cf_look(cf), cs2, 17n, Lw3.bps(Rn.nreg(Rn.cf_size(cf), cs2, Rn.cf_k(cf)), cs2, bp2))), (hx, ht)))
# the read's three facts from the lbt2 / lrq pair and lrz's SPI
def FED0J3(-c: C.Cb, +bspec: Bool, +bp: U32, +bp2: U32, -xs: List<&1, C.Sx>, +fd: Pl.Found, +bspec2: Bool, +bp3: U32, -t: C.Rt, +st: Pl.PSt, +tot0: U32, +cf: Rn.Cf, +t16: Nat, +spec: Bool, +cs: U32, +q3: U32, -got: List<&1, C.Rg>, +p: U32, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +S: Nat, +C: Nat, +Wt: List<&2, U32>, +P: Nat, +P2: Nat, +P3: Nat, +L: Nat, +pb: Lb.PB<P, P2, P3, S, C>,
    +Xn: Nat, +hL: {0n == L : Nat}, +x0: {Nat.is_lt(0n, Xn) == True{} : Bool}, +xb: {Nat.is_lt(Xn, 1n+Nat.add(S, C)) == True{} : Bool},
    +nqp: Sigma<&2, &2, Lb2.NXP(Rn.nx_both(Rn.both(xs, c, Rn.fuel_of(cf), t), cf, t16, st, bspec, bp, bp2, tot0, bspec2, bp3, spec, (p + cs : U32), Rn.rt_tree(32n, Rn.rt_leaves(Con{Rn.region(spec, Rn.cf_size(cf), cs, p, Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p), Dv.slice(z, D.pick(U32.is_eq(Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p), 0), 0, p), Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p))), got}, []))), P2, P3, Nat.add(P3, Xn), S), _ => Lrq.NXQ(Rn.nx_both(Rn.both(xs, c, Rn.fuel_of(cf), t), cf, t16, st, bspec, bp, bp2, tot0, bspec2, bp3, spec, (p + cs : U32), Rn.rt_tree(32n, Rn.rt_leaves(Con{Rn.region(spec, Rn.cf_size(cf), cs, p, Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p), Dv.slice(z, D.pick(U32.is_eq(Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p), 0), 0, p), Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p))), got}, []))), z)>, +spi: Lrz.SPI(Rn.asked(0n, c, Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, st, tot0, cf, t16, spec, cs, q3, Con{Rn.region(spec, Rn.cf_size(cf), cs, p, Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p), Dv.slice(z, D.pick(U32.is_eq(Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p), 0), 0, p), Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p))), got}, (p + cs : U32)), Wt, z, K, out, e, lim, e32))
    -> Sigma<&2, &2, Ldv.IX<Rn.asked(0n, c, Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, st, tot0, cf, t16, spec, cs, q3, Con{Rn.region(spec, Rn.cf_size(cf), cs, p, Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p), Dv.slice(z, D.pick(U32.is_eq(Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p), 0), 0, p), Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p))), got}, (p + cs : U32)), S, C>, _ => Sigma<&2, &2, Lrq.SPQ(Rn.asked(0n, c, Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, st, tot0, cf, t16, spec, cs, q3, Con{Rn.region(spec, Rn.cf_size(cf), cs, p, Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p), Dv.slice(z, D.pick(U32.is_eq(Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p), 0), 0, p), Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p))), got}, (p + cs : U32)), z), _ => Lrz.SPI(Rn.asked(0n, c, Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, st, tot0, cf, t16, spec, cs, q3, Con{Rn.region(spec, Rn.cf_size(cf), cs, p, Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p), Dv.slice(z, D.pick(U32.is_eq(Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p), 0), 0, p), Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p))), got}, (p + cs : U32)), Wt, z, K, out, e, lim, e32)>>:
  match nqp:
    case (+nx, +nq):
      (Ldv.IB{P, P2, P3, L, pb, (Xn, (Equal.sym(Nat, 0n, L, hL), (nx, (x0, xb))))}, (nq, spi))

# the last read, once X and T are pinned: lbt2 / lrq over run_b at (X, T),
# moved back to (xs, t); lrz's FED0I at (xs, t)
def FED0J2(c: C.Cb, +bspec: Bool, +bp: U32, +bp2: U32, xs: List<&1, C.Sx>, +fd: Pl.Found, +bspec2: Bool, +bp3: U32, t: C.Rt, +st: Pl.PSt, +tot0: U32, +cf: Rn.Cf, +t16: Nat, +spec: Bool, +cs: U32, +q3: U32, -got: List<&1, C.Rg>, +p: U32, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +S: Nat, +C: Nat, +gl: GL<z, K, out, e, lim, e32, S, C>, +Wt: List<&2, U32>, +P: Nat, +P2: Nat, +P3: Nat, +L: Nat, +pb: Lb.PB<P, P2, P3, S, C>,
    +h: Lb2.PWP(Rn.Pw{c, Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, st, tot0, cf, t16, Rn.Rq{spec, cs, q3, got, p, 0n}}, P, P2, P3, S, L, C),
    +hq: Lrq.PWQ(Rn.Pw{c, Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, st, tot0, cf, t16, Rn.Rq{spec, cs, q3, got, p, 0n}}, z),
    +hi: Lrz.PWI(Rn.Pw{c, Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, st, tot0, cf, t16, Rn.Rq{spec, cs, q3, got, p, 0n}}, Wt, z, K, out, e, lim, e32), t3v: C.Rt, +ht3: {t3v == Rn.rt_tree(32n, Rn.rt_leaves(Con{Rn.region(spec, Rn.cf_size(cf), cs, p, Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p), Dv.slice(z, D.pick(U32.is_eq(Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p), 0), 0, p), Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p))), got}, [])) : C.Rt},
    pin: Sigma<&1, &1, List<&1, C.Sx>, X => Sigma<&1, &1, C.Rt, T => Sigma<&2, &2, {xs == X : List<&1, C.Sx>}, _ => {t == T : C.Rt}>>>)
    -> Sigma<&2, &2, Ldv.IX<Rn.asked(0n, c, Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, st, tot0, cf, t16, spec, cs, q3, Con{Rn.region(spec, Rn.cf_size(cf), cs, p, Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p), Dv.slice(z, D.pick(U32.is_eq(Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p), 0), 0, p), Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p))), got}, (p + cs : U32)), S, C>, _ => Sigma<&2, &2, Lrq.SPQ(Rn.asked(0n, c, Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, st, tot0, cf, t16, spec, cs, q3, Con{Rn.region(spec, Rn.cf_size(cf), cs, p, Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p), Dv.slice(z, D.pick(U32.is_eq(Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p), 0), 0, p), Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p))), got}, (p + cs : U32)), z), _ => Lrz.SPI(Rn.asked(0n, c, Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, st, tot0, cf, t16, spec, cs, q3, Con{Rn.region(spec, Rn.cf_size(cf), cs, p, Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p), Dv.slice(z, D.pick(U32.is_eq(Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p), 0), 0, p), Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p))), got}, (p + cs : U32)), Wt, z, K, out, e, lim, e32)>>:
  match gl:
    case GL{+hk, +e15, +h15, +hQ, +pq, +hp, +hp32, +h32e, +he, +hlim, +hz, +Pc, +vv, +cfx, +hv, +hzv, +hLL, +ch, +e31, +h31, +hC, +hW}:
      match h:
        case (+hS, +r1):
          match r1:
            case (+hb, +r2):
              match hb:
                case (+h1, +hr):
                  match hr:
                    case (+h2, +h3):
                      match r2:
                        case (+hL, +r3):
                          match r3:
                            case (+hPl, +r4):
                              match r4:
                                case (+hq3, +r5):
                                  match r5:
                                    case (+cp, +r6):
                                      match r6:
                                        case (+hcp, +r7):
                                          match r7:
                                            case (+hcC, +r8):
                                              match r8:
                                                case (+j, +r9):
                                                  match r9:
                                                    case (+hpj, +hn):
                                                      match hq:
                                                        case (+hbq, +s2):
                                                          match hbq:
                                                            case (+hl, +hbq2):
                                                              match hbq2:
                                                                case (+hxs, +htq):
                                                                  match s2:
                                                                    case (+cr, +s3):
                                                                      match s3:
                                                                        case (+hqq, +s4):
                                                                          match s4:
                                                                            case (+eq, +eb):
                                                                              match pin:
                                                                                case (X, pn1):
                                                                                  match pn1:
                                                                                    case (T, pn2):
                                                                                      match pn2:
                                                                                        case (+ex, +et):
                                                                                          +size = Rn.cf_size(cf)
                                                                                          +look = Rn.cf_look(cf)
                                                                                          +k = Rn.cf_k(cf)
                                                                                          +VN2 = Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p)
                                                                                          +NR = Rn.nreg(size, cs, k)
                                                                                          +h4 = Lb2.NW(p, size, cs, k, P, P2, P3, S, C, j, L, cp, e32, h32e, hcp, hcC, hn, hS, hpj, pb, hPl, hW)
                                                                                          +Xn = Nat.mul(1n+j, U32.to_nat(cs))
                                                                                          +e1 = Equal.trans(List<&1, C.Rt>, Rn.rt_leaves(got, [C.RLeaf{Rn.region(spec, size, cs, p, VN2, Dv.slice(z, D.pick(U32.is_eq(VN2, 0), 0, p), VN2))}]), Rn.rt_leaves(got, [C.RLeaf{Rn.region(spec, size, cs, p, VN2, Lw1.vwa(z, p, VN2, 17n))}]), Lw3.rtq(z, spec, size, look, cs, 17n, Lw3.bps(NR, cs, q3)),
                                                                                            Equal.cong(Array<U32>, List<&1, C.Rt>, a => Rn.rt_leaves(got, [C.RLeaf{Rn.region(spec, size, cs, p, VN2, a)}]), Dv.slice(z, D.pick(U32.is_eq(VN2, 0), 0, p), VN2), Lw1.vwa(z, p, VN2, 17n), Lrq.SLV(z, p, VN2, Lrq.VNB(size, look, cs, p, cr, hl))),
                                                                                            eq)
                                                                                          +e2 = Equal.trans(List<&1, C.Rt>, Rn.rt_leaves(got, [C.RLeaf{Rn.region(spec, size, cs, p, VN2, Dv.slice(z, D.pick(U32.is_eq(VN2, 0), 0, p), VN2))}]), Lw3.rtq(z, spec, size, look, cs, 17n, Lw3.bps(NR, cs, q3)), Lw3.rtq(z, spec, size, look, cs, 17n, Lw3.bps(NR, cs, bp3)), e1,
                                                                                            Equal.cong(U32, List<&1, C.Rt>, q => Lw3.rtq(z, spec, size, look, cs, 17n, Lw3.bps(NR, cs, q)), q3, bp3, hqq))
                                                                                          +eT = Equal.cong(List<&1, C.Rt>, C.Rt, ll => Rn.rt_tree(32n, ll), Rn.rt_leaves(got, [C.RLeaf{Rn.region(spec, size, cs, p, VN2, Dv.slice(z, D.pick(U32.is_eq(VN2, 0), 0, p), VN2))}]), Lw3.rtq(z, spec, size, look, cs, 17n, Lw3.bps(NR, cs, bp3)), e2)
                                                                                          +eB = Equal.trans(U32, (p + cs : U32), Lrq.bnd(NR, cs, q3), Lrq.bnd(NR, cs, bp3), eb, Equal.cong(U32, U32, q => Lrq.bnd(NR, cs, q), q3, bp3, hqq))
                                                                                          +hP = Nt.lt.sub(U32.to_nat(bp), P, U32.to_nat(size), h1, Nt.lt.sub2(P, U32.to_nat(size), S, hS, hPl))
                                                                                          FED0J3(c, bspec, bp, bp2, xs, fd, bspec2, bp3, t, st, tot0, cf, t16, spec, cs, q3, got, p, z, K, out, e, lim, e32, S, C, Wt, P, P2, P3, L, pb, Xn, hL, Lb2.X0(j, U32.to_nat(cs), cp, hcp), Lb2.XB(size, cs, k, S, C, j, L, cp, hcp, hcC, hn, hS),
                                                                                            (%Equal.sym(List<&1, C.Sx>, xs, X, ex) : Sigma<&2, &2, Lb2.NXP(Rn.nx_both(Rn.both(_, c, Rn.fuel_of(cf), t), cf, t16, st, bspec, bp, bp2, tot0, bspec2, bp3, spec, (p + cs : U32), Rn.rt_tree(32n, Rn.rt_leaves(Con{Rn.region(spec, Rn.cf_size(cf), cs, p, Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p), Dv.slice(z, D.pick(U32.is_eq(Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p), 0), 0, p), Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p))), got}, []))), P2, P3, Nat.add(P3, Xn), S), _ => Lrq.NXQ(Rn.nx_both(Rn.both(_, c, Rn.fuel_of(cf), t), cf, t16, st, bspec, bp, bp2, tot0, bspec2, bp3, spec, (p + cs : U32), Rn.rt_tree(32n, Rn.rt_leaves(Con{Rn.region(spec, Rn.cf_size(cf), cs, p, Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p), Dv.slice(z, D.pick(U32.is_eq(Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p), 0), 0, p), Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p))), got}, []))), z)>;
                                                                                              (%Equal.sym(C.Rt, t, T, et) : Sigma<&2, &2, Lb2.NXP(Rn.nx_both(Rn.both(X, c, Rn.fuel_of(cf), _), cf, t16, st, bspec, bp, bp2, tot0, bspec2, bp3, spec, (p + cs : U32), Rn.rt_tree(32n, Rn.rt_leaves(Con{Rn.region(spec, Rn.cf_size(cf), cs, p, Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p), Dv.slice(z, D.pick(U32.is_eq(Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p), 0), 0, p), Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p))), got}, []))), P2, P3, Nat.add(P3, Xn), S), _ => Lrq.NXQ(Rn.nx_both(Rn.both(X, c, Rn.fuel_of(cf), _), cf, t16, st, bspec, bp, bp2, tot0, bspec2, bp3, spec, (p + cs : U32), Rn.rt_tree(32n, Rn.rt_leaves(Con{Rn.region(spec, Rn.cf_size(cf), cs, p, Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p), Dv.slice(z, D.pick(U32.is_eq(Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p), 0), 0, p), Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p))), got}, []))), z)>;
                                                                                                NXBJ(cf, Rn.both(X, c, Rn.fuel_of(cf), T), t16, st, bspec, bp, bp2, tot0, bspec2, bp3, spec, (p + cs : U32), Rn.rt_tree(32n, Rn.rt_leaves(Con{Rn.region(spec, Rn.cf_size(cf), cs, p, Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p), Dv.slice(z, D.pick(U32.is_eq(Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p), 0), 0, p), Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p))), got}, [])), P2, P3, Nat.add(P3, Xn), S, hS, h2, h3, h4, z, hl,
                                                                                                  Lrq.DEC(T, z, bspec2, size, look, k, bp2, bp3, (%et : Lrq.TQ<_, z, bspec2, size, look, k, bp2, bp3>; htq)),
                                                                                                  Lrq.TB{cs, cr, eT, eB}))),
                                                                                            (%ht3 : Lrz.NXI(Rn.run_b(Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, c, st, tot0, cf, t16, spec, (p + cs : U32), _), Wt, z, K, out, e, lim, e32);
                                                                                              Lfc.FED0I(c, bspec, bp, bp2, xs, fd, bspec2, bp3, t, st, tot0, cf, t16, spec, (p + cs : U32), t3v, Wt, z, K, out, e, lim, e32, hk, e15, h15, hQ, pq, hp, hp32, h32e, he, hlim, hz, HLK(cf, hl), Pc, vv, cfx, hv, hzv, hLL, hP, ch,
                                                                                                (%Equal.sym(C.Rt, t3v, Rn.rt_tree(32n, Rn.rt_leaves(Con{Rn.region(spec, Rn.cf_size(cf), cs, p, Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p), Dv.slice(z, D.pick(U32.is_eq(Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p), 0), 0, p), Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p))), got}, [])), ht3) : Lrz.TBF<_, z, spec, size, look, k, bp3, (p + cs : U32)>; Lrz.TF{cs, cr, eT, eB}), hi)))

# a batch's last read (left = 0)
def FED0J(c: C.Cb, +bspec: Bool, +bp: U32, +bp2: U32, xs: List<&1, C.Sx>, +fd: Pl.Found, +bspec2: Bool, +bp3: U32, t: C.Rt, +st: Pl.PSt, +tot0: U32, +cf: Rn.Cf, +t16: Nat, +spec: Bool, +cs: U32, +q3: U32, got: List<&1, C.Rg>, +p: U32, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +S: Nat, +C: Nat, +gl: GL<z, K, out, e, lim, e32, S, C>, +Wt: List<&2, U32>, +P: Nat, +P2: Nat, +P3: Nat, +L: Nat, +pb: Lb.PB<P, P2, P3, S, C>,
    +h: Lb2.PWP(Rn.Pw{c, Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, st, tot0, cf, t16, Rn.Rq{spec, cs, q3, got, p, 0n}}, P, P2, P3, S, L, C),
    +hq: Lrq.PWQ(Rn.Pw{c, Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, st, tot0, cf, t16, Rn.Rq{spec, cs, q3, got, p, 0n}}, z),
    +hi: Lrz.PWI(Rn.Pw{c, Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, st, tot0, cf, t16, Rn.Rq{spec, cs, q3, got, p, 0n}}, Wt, z, K, out, e, lim, e32))
    -> Sigma<&2, &2, Ldv.IX<Rn.asked(0n, c, Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, st, tot0, cf, t16, spec, cs, q3, Con{Rn.region(spec, Rn.cf_size(cf), cs, p, Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p), Dv.slice(z, D.pick(U32.is_eq(Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p), 0), 0, p), Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p))), got}, (p + cs : U32)), S, C>, _ => Sigma<&2, &2, Lrq.SPQ(Rn.asked(0n, c, Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, st, tot0, cf, t16, spec, cs, q3, Con{Rn.region(spec, Rn.cf_size(cf), cs, p, Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p), Dv.slice(z, D.pick(U32.is_eq(Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p), 0), 0, p), Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p))), got}, (p + cs : U32)), z), _ => Lrz.SPI(Rn.asked(0n, c, Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, st, tot0, cf, t16, spec, cs, q3, Con{Rn.region(spec, Rn.cf_size(cf), cs, p, Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p), Dv.slice(z, D.pick(U32.is_eq(Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p), 0), 0, p), Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p))), got}, (p + cs : U32)), Wt, z, K, out, e, lim, e32)>>:
  FED0J2(c, bspec, bp, bp2, xs, fd, bspec2, bp3, t, st, tot0, cf, t16, spec, cs, q3, got, p, z, K, out, e, lim, e32, S, C, gl, Wt, P, P2, P3, L, pb, h, hq, hi, Rn.rt_tree(32n, Rn.rt_leaves(Con{Rn.region(spec, Rn.cf_size(cf), cs, p, Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p), Dv.slice(z, D.pick(U32.is_eq(Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p), 0), 0, p), Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p))), got}, [])), {==}, PIN(c, bspec, bp, bp2, xs, t, bspec2, bp3, cf, Wt, z, K, out, e, lim, e32, hi))

# a read: reads left (1 + l2) or the last
def RDL(left: Nat, c: C.Cb, +bspec: Bool, +bp: U32, +bp2: U32, xs: List<&1, C.Sx>, +fd: Pl.Found, +bspec2: Bool, +bp3: U32, t: C.Rt, +st: Pl.PSt, +tot0: U32, +cf: Rn.Cf, +t16: Nat, +spec: Bool, +cs: U32, +q3: U32, got: List<&1, C.Rg>, +p: U32, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +S: Nat, +C: Nat, +gl: GL<z, K, out, e, lim, e32, S, C>, +Wt: List<&2, U32>, +P: Nat, +P2: Nat, +P3: Nat, +L: Nat, +pb: Lb.PB<P, P2, P3, S, C>,
    +h: Lb2.PWP(Rn.Pw{c, Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, st, tot0, cf, t16, Rn.Rq{spec, cs, q3, got, p, left}}, P, P2, P3, S, L, C),
    +hq: Lrq.PWQ(Rn.Pw{c, Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, st, tot0, cf, t16, Rn.Rq{spec, cs, q3, got, p, left}}, z),
    +hi: Lrz.PWI(Rn.Pw{c, Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, st, tot0, cf, t16, Rn.Rq{spec, cs, q3, got, p, left}}, Wt, z, K, out, e, lim, e32))
    -> Sigma<&2, &2, Ldv.IX<Rn.asked(left, c, Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, st, tot0, cf, t16, spec, cs, q3, Con{Rn.region(spec, Rn.cf_size(cf), cs, p, Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p), Dv.slice(z, D.pick(U32.is_eq(Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p), 0), 0, p), Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p))), got}, (p + cs : U32)), S, C>, _ => Sigma<&2, &2, Lrq.SPQ(Rn.asked(left, c, Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, st, tot0, cf, t16, spec, cs, q3, Con{Rn.region(spec, Rn.cf_size(cf), cs, p, Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p), Dv.slice(z, D.pick(U32.is_eq(Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p), 0), 0, p), Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p))), got}, (p + cs : U32)), z), _ => Lrz.SPI(Rn.asked(left, c, Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, st, tot0, cf, t16, spec, cs, q3, Con{Rn.region(spec, Rn.cf_size(cf), cs, p, Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p), Dv.slice(z, D.pick(U32.is_eq(Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p), 0), 0, p), Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p))), got}, (p + cs : U32)), Wt, z, K, out, e, lim, e32)>>:
  match left:
    case 0n:
      FED0J(c, bspec, bp, bp2, xs, fd, bspec2, bp3, t, st, tot0, cf, t16, spec, cs, q3, got, p, z, K, out, e, lim, e32, S, C, gl, Wt, P, P2, P3, L, pb, h, hq, hi)
    case 1n+(+l2):
      match gl:
        case GL{+hk, +e15, +h15, +hQ, +pq, +hp, +hp32, +h32e, +he, +hlim, +hz, +Pc, +vv, +cfx, +hv, +hzv, +hLL, +ch, +e31, +h31, +hC, +hW}:
          (Ldv.IB{P, P2, P3, L, pb, Lb2.FED1(l2, c, bspec, bp, bp2, xs, fd, bspec2, bp3, t, st, tot0, cf, t16, spec, cs, q3, got, Con{Rn.region(spec, Rn.cf_size(cf), cs, p, Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p), Dv.slice(z, D.pick(U32.is_eq(Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p), 0), 0, p), Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p))), got}, p, P, P2, P3, S, L, C, e32, h32e, pb, hW, h)},
            (Lrq.FED1Q(l2, c, bspec, bp, bp2, xs, fd, bspec2, bp3, t, st, tot0, cf, t16, spec, cs, q3, got, p, z, hq),
              Lbe.FED1I(l2, c, bspec, bp, bp2, xs, fd, bspec2, bp3, t, st, tot0, cf, t16, spec, cs, q3, got, p, Dv.slice(z, D.pick(U32.is_eq(Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p), 0), 0, p), Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p)), Wt, z, K, out, e, lim, e32, hi)))

# Exported: a read the drive answers, all three facts
def RDJ(w: Rn.Pw, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +S: Nat, +C: Nat, +gl: GL<z, K, out, e, lim, e32, S, C>, +Wt: List<&2, U32>, +iv: Ldv.IV(Rn.SIn{w}, S, C), +hq: Lrq.PWQ(w, z), +hi: Lrz.PWI(w, Wt, z, K, out, e, lim, e32))
    -> Sigma<&2, &2, Ldv.IX<Dv.ask(Rn.want(w), z), S, C>, _ => Sigma<&2, &2, Lrq.SPQ(Dv.ask(Rn.want(w), z), z), _ => Lrz.SPI(Dv.ask(Rn.want(w), z), Wt, z, K, out, e, lim, e32)>>:
  match w:
    case Rn.Pw{c, b, +st, +tot0, +cf, +t16, rq}:
      match b:
        case Rn.Bt{+bspec, +bp, +bp2, xs, +fd, +bspec2, +bp3, t}:
          match rq:
            case Rn.Rq{+spec, +cs, +q3, got, +p, left}:
              match iv:
                case (+P, +i1):
                  match i1:
                    case (+P2, +i2):
                      match i2:
                        case (+P3, +i3):
                          match i3:
                            case (+pb, +i4):
                              match i4:
                                case (+L, +h):
                                  RDL(left, c, bspec, bp, bp2, xs, fd, bspec2, bp3, t, st, tot0, cf, t16, spec, cs, q3, got, p, z, K, out, e, lim, e32, S, C, gl, Wt, P, P2, P3, L, pb, h, hq, hi)
# A step
# ------

# the three facts at a step's bytes (n), from the lbt2 / lrq pair and SPI
def ASM(-n: Rn.Nx, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +S: Nat, +C: Nat, +Wt2: List<&2, U32>, +P: Nat, +P2: Nat, +P3: Nat, +pb: Lb.PB<P, P2, P3, S, C>, +nqp: Sigma<&2, &2, Lb2.NXP(n, P, P2, P3, S), _ => Lrq.NXQ(n, z)>, +spi: Lrz.SPI(Rn.SOut{n}, Wt2, z, K, out, e, lim, e32))
    -> Sigma<&2, &2, Ldv.IX<Rn.SOut{n}, S, C>, _ => Sigma<&2, &2, Lrq.SPQ(Rn.SOut{n}, z), _ => Lrz.SPI(Rn.SOut{n}, Wt2, z, K, out, e, lim, e32)>>:
  match nqp:
    case (+nx, +nq):
      (Ldv.IA{(P, (P2, (P3, (pb, nx))))}, (nq, spi))

# the next batch's reads asked (end False): lbt2's GO, GOQE, and SPI given
def TJF(c: C.Cb, +spec: Bool, +bp: U32, +bp2: U32, xs: List<&1, C.Sx>, +fd: Pl.Found, +spec2: Bool, +bp3: U32, t: C.Rt, +l: Rn.Lp, +cf: Rn.Cf, +t16: Nat, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +S: Nat, +C: Nat, +gl: GL<z, K, out, e, lim, e32, S, C>, +Wt2: List<&2, U32>, +P: Nat, +P2: Nat, +P3: Nat, +pb: Lb.PB<P, P2, P3, S, C>,
    +hn: {U32.is_le(Rn.cf_size(cf), bp) == False{} : Bool}, +hzP: Lb2.PZP(Rn.Pz{c, [], Rn.Bt{spec, bp, bp2, xs, fd, spec2, bp3, t}, l, cf, t16}, P, P2, P3, S), +hzQ: Lrq.PZQ(Rn.Pz{c, [], Rn.Bt{spec, bp, bp2, xs, fd, spec2, bp3, t}, l, cf, t16}, z), +spi: Lrz.SPI(Rn.turn(False{}, c, Rn.Bt{spec, bp, bp2, xs, fd, spec2, bp3, t}, l, cf, t16), Wt2, z, K, out, e, lim, e32))
    -> Sigma<&2, &2, Ldv.IX<Rn.turn(False{}, c, Rn.Bt{spec, bp, bp2, xs, fd, spec2, bp3, t}, l, cf, t16), S, C>, _ => Sigma<&2, &2, Lrq.SPQ(Rn.turn(False{}, c, Rn.Bt{spec, bp, bp2, xs, fd, spec2, bp3, t}, l, cf, t16), z), _ => Lrz.SPI(Rn.turn(False{}, c, Rn.Bt{spec, bp, bp2, xs, fd, spec2, bp3, t}, l, cf, t16), Wt2, z, K, out, e, lim, e32)>>:
  match l:
    case Rn.Lp{+st, +sn, +tot}:
      match gl:
        case GL{+hk, +e15, +h15, +hQ, +pq, +hp, +hp32, +h32e, +he, +hlim, +hz, +Pc, +vv, +cfx, +hv, +hzv, +hLL, +ch, +e31, +h31, +hC, +hW}:
          match hzP:
            case (+hS, +hb):
              match hb:
                case (+h1, +hr):
                  +size = Rn.cf_size(cf)
                  +e1 = Equal.trans(Bool, Bool.not(Nat.is_lt(U32.to_nat(bp), U32.to_nat(size))), U32.is_le(size, bp), False{}, Equal.sym(Bool, U32.is_le(size, bp), Bool.not(Nat.is_lt(U32.to_nat(bp), U32.to_nat(size))), Arr.BP.U.le(size, bp)), hn)
                  +e2 = Lb2.NOTF(Nat.is_lt(U32.to_nat(bp), U32.to_nat(size)), e1)
                  (Ldv.IA{(P, (P2, (P3, (pb, Lb2.GO(cf, Rn.Bt{spec, bp, bp2, xs, fd, spec2, bp3, t}, Pl.plan(t16, st, sn, fd), c, t16, tot, P, P2, P3, S, C, hC, hS, (h1, hr),
                    (%hS : {Nat.is_lt(P, _) == True{} : Bool}; (%h1 : {Nat.is_lt(_, U32.to_nat(size)) == True{} : Bool}; e2)))))))},
                    (GOQE(cf, spec, bp, bp2, xs, fd, spec2, bp3, t, Pl.plan(t16, st, sn, fd), c, t16, tot, z, hzQ), spi))

# a batch's end: the decoder's end (True) or the next batch (False)
def TJ(en: Bool, c: C.Cb, +spec: Bool, +bp: U32, +bp2: U32, xs: List<&1, C.Sx>, +fd: Pl.Found, +spec2: Bool, +bp3: U32, t: C.Rt, +l: Rn.Lp, +cf: Rn.Cf, +t16: Nat, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +S: Nat, +C: Nat, +gl: GL<z, K, out, e, lim, e32, S, C>, +Wt2: List<&2, U32>, +P: Nat, +P2: Nat, +P3: Nat, +pb: Lb.PB<P, P2, P3, S, C>,
    +he0: {U32.is_le(Rn.cf_size(cf), bp) == en : Bool}, +hzP: Lb2.PZP(Rn.Pz{c, [], Rn.Bt{spec, bp, bp2, xs, fd, spec2, bp3, t}, l, cf, t16}, P, P2, P3, S), +hzQ: Lrq.PZQ(Rn.Pz{c, [], Rn.Bt{spec, bp, bp2, xs, fd, spec2, bp3, t}, l, cf, t16}, z), +hzI: Lrz.PZI(Rn.Pz{c, [], Rn.Bt{spec, bp, bp2, xs, fd, spec2, bp3, t}, l, cf, t16}, Wt2, z, K, out, e, lim, e32))
    -> Sigma<&2, &2, Ldv.IX<Rn.turn(en, c, Rn.Bt{spec, bp, bp2, xs, fd, spec2, bp3, t}, l, cf, t16), S, C>, _ => Sigma<&2, &2, Lrq.SPQ(Rn.turn(en, c, Rn.Bt{spec, bp, bp2, xs, fd, spec2, bp3, t}, l, cf, t16), z), _ => Lrz.SPI(Rn.turn(en, c, Rn.Bt{spec, bp, bp2, xs, fd, spec2, bp3, t}, l, cf, t16), Wt2, z, K, out, e, lim, e32)>>:
  match en:
    case True{}:
      match gl:
        case GL{+hk, +e15, +h15, +hQ, +pq, +hp, +hp32, +h32e, +he, +hlim, +hz, +Pc, +vv, +cfx, +hv, +hzv, +hLL, +ch, +e31, +h31, +hC, +hW}:
          ASM(Rn.last(c, Rn.Bt{spec, bp, bp2, xs, fd, spec2, bp3, t}, l, cf, t16), z, K, out, e, lim, e32, S, C, Wt2, P, P2, P3, pb, LASTJ(cf, c, Rn.Bt{spec, bp, bp2, xs, fd, spec2, bp3, t}, l, t16, P, P2, P3, S, z, hzP, hzQ),
            (%he0 : Lrz.SPI(Rn.turn(_, c, Rn.Bt{spec, bp, bp2, xs, fd, spec2, bp3, t}, l, cf, t16), Wt2, z, K, out, e, lim, e32);
              Lnd.ENDQ(c, spec, bp, bp2, xs, fd, spec2, bp3, t, l, cf, t16, Wt2, z, K, out, e, lim, e32, hk, e31, h31, he0, hzI)))
    case False{}:
      TJF(c, spec, bp, bp2, xs, fd, spec2, bp3, t, l, cf, t16, z, K, out, e, lim, e32, S, C, gl, Wt2, P, P2, P3, pb, he0, hzP, hzQ,
        (%he0 : Lrz.SPI(Rn.turn(_, c, Rn.Bt{spec, bp, bp2, xs, fd, spec2, bp3, t}, l, cf, t16), Wt2, z, K, out, e, lim, e32);
          Lbe.NEXTNI(c, spec, bp, bp2, xs, fd, spec2, bp3, t, l, cf, t16, Wt2, z, K, out, e, lim, e32, he0, hzI)))

# a step inside a batch (rest Con): lbt2 / lrq by MOREJ, lrz's STEPD at QD
def STC(c: C.Cb, x: C.Sx, tl: List<&1, C.Sx>, +spec: Bool, +bp: U32, +bp2: U32, xs: List<&1, C.Sx>, +fd: Pl.Found, +spec2: Bool, +bp3: U32, t: C.Rt, +l: Rn.Lp, +cf: Rn.Cf, +t16: Nat, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +S: Nat, +C: Nat, +gl: GL<z, K, out, e, lim, e32, S, C>, +Wt2: List<&2, U32>, +P: Nat, +P2: Nat, +P3: Nat, +pb: Lb.PB<P, P2, P3, S, C>,
    +hzP: Lb2.PZP(Rn.Pz{c, Con{x, tl}, Rn.Bt{spec, bp, bp2, xs, fd, spec2, bp3, t}, l, cf, t16}, P, P2, P3, S), +hzQ: Lrq.PZQ(Rn.Pz{c, Con{x, tl}, Rn.Bt{spec, bp, bp2, xs, fd, spec2, bp3, t}, l, cf, t16}, z), +hzI: Lrz.PZI(Rn.Pz{c, Con{x, tl}, Rn.Bt{spec, bp, bp2, xs, fd, spec2, bp3, t}, l, cf, t16}, Wt2, z, K, out, e, lim, e32))
    -> Sigma<&2, &2, Ldv.IX<Rn.next(Rn.Pz{c, Con{x, tl}, Rn.Bt{spec, bp, bp2, xs, fd, spec2, bp3, t}, l, cf, t16}), S, C>, _ => Sigma<&2, &2, Lrq.SPQ(Rn.next(Rn.Pz{c, Con{x, tl}, Rn.Bt{spec, bp, bp2, xs, fd, spec2, bp3, t}, l, cf, t16}), z), _ => Lrz.SPI(Rn.next(Rn.Pz{c, Con{x, tl}, Rn.Bt{spec, bp, bp2, xs, fd, spec2, bp3, t}, l, cf, t16}), Wt2, z, K, out, e, lim, e32)>>:
  match gl:
    case GL{+hk, +e15, +h15, +hQ, +pq, +hp, +hp32, +h32e, +he, +hlim, +hz, +Pc, +vv, +cfx, +hv, +hzv, +hLL, +ch, +e31, +h31, +hC, +hW}:
      match hzI:
        case (+gf, +rq):
          match rq:
            case Lrz.QA{+ec, +er, +ex, +et, +h0, +h1, +h2, +ew}:
              Nt.clash.ft(Sigma<&2, &2, Ldv.IX<Rn.next(Rn.Pz{c, Con{x, tl}, Rn.Bt{spec, bp, bp2, xs, fd, spec2, bp3, t}, l, cf, t16}), S, C>, _ => Sigma<&2, &2, Lrq.SPQ(Rn.next(Rn.Pz{c, Con{x, tl}, Rn.Bt{spec, bp, bp2, xs, fd, spec2, bp3, t}, l, cf, t16}), z), _ => Lrz.SPI(Rn.next(Rn.Pz{c, Con{x, tl}, Rn.Bt{spec, bp, bp2, xs, fd, spec2, bp3, t}, l, cf, t16}), Wt2, z, K, out, e, lim, e32)>>, CNIL(x, tl, er))
            case Lrz.QB{+ec, +er, +ex, +h0, +h1, +tb, +ew}:
              Nt.clash.ft(Sigma<&2, &2, Ldv.IX<Rn.next(Rn.Pz{c, Con{x, tl}, Rn.Bt{spec, bp, bp2, xs, fd, spec2, bp3, t}, l, cf, t16}), S, C>, _ => Sigma<&2, &2, Lrq.SPQ(Rn.next(Rn.Pz{c, Con{x, tl}, Rn.Bt{spec, bp, bp2, xs, fd, spec2, bp3, t}, l, cf, t16}), z), _ => Lrz.SPI(Rn.next(Rn.Pz{c, Con{x, tl}, Rn.Bt{spec, bp, bp2, xs, fd, spec2, bp3, t}, l, cf, t16}), Wt2, z, K, out, e, lim, e32)>>, CNIL(x, tl, er))
            case Lrz.QC{+ec, +er, +h0, +xb, +tb, +ew}:
              Nt.clash.ft(Sigma<&2, &2, Ldv.IX<Rn.next(Rn.Pz{c, Con{x, tl}, Rn.Bt{spec, bp, bp2, xs, fd, spec2, bp3, t}, l, cf, t16}), S, C>, _ => Sigma<&2, &2, Lrq.SPQ(Rn.next(Rn.Pz{c, Con{x, tl}, Rn.Bt{spec, bp, bp2, xs, fd, spec2, bp3, t}, l, cf, t16}), z), _ => Lrz.SPI(Rn.next(Rn.Pz{c, Con{x, tl}, Rn.Bt{spec, bp, bp2, xs, fd, spec2, bp3, t}, l, cf, t16}), Wt2, z, K, out, e, lim, e32)>>, CNIL(x, tl, er))
            case Lrz.QD{+w, +j, +d, +I, +N, +n, +eof, +Pq, +v, +base, +stop, +G, +m, +son, +vds, +Jall, +B, +Tq, +ec, +er, +cri, +hB0, +nv, +xb, +tb}:
              ASM(Rn.more(Rn.run(Con{x, tl}, c, Rn.fuel_of(cf)), Rn.Bt{spec, bp, bp2, xs, fd, spec2, bp3, t}, l, cf, t16), z, K, out, e, lim, e32, S, C, Wt2, P, P2, P3, pb,
                MOREJ(cf, Rn.run(Con{x, tl}, c, Rn.fuel_of(cf)), Rn.Bt{spec, bp, bp2, xs, fd, spec2, bp3, t}, l, t16, P, P2, P3, S, z, hzP, hzQ),
                Lrz.STEPD(c, x, tl, spec, bp, bp2, xs, fd, spec2, bp3, t, l, cf, t16, Wt2, z, K, out, e, lim, e32, hk, e15, h15, hQ, pq, hp, hp32, h32e, he, hlim,
                  w, j, d, I, N, n, eof, Pq, v, base, stop, G, m, son, vds, Jall, B, Tq, ec, er, gf, cri, hB0, nv, xb, tb))

# Exported: run.bend's next from a decoder between steps (starts P..P3 with
# lbt2's PZP, lrq's PZQ, lrz's PZI at bytes Wt2), all three facts
def STJ0(zz: Rn.Pz, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +S: Nat, +C: Nat, +gl: GL<z, K, out, e, lim, e32, S, C>, +Wt2: List<&2, U32>, +P: Nat, +P2: Nat, +P3: Nat, +pb: Lb.PB<P, P2, P3, S, C>,
    +hzP: Lb2.PZP(zz, P, P2, P3, S), +hzQ: Lrq.PZQ(zz, z), +hzI: Lrz.PZI(zz, Wt2, z, K, out, e, lim, e32))
    -> Sigma<&2, &2, Ldv.IX<Rn.next(zz), S, C>, _ => Sigma<&2, &2, Lrq.SPQ(Rn.next(zz), z), _ => Lrz.SPI(Rn.next(zz), Wt2, z, K, out, e, lim, e32)>>:
  match zz:
    case Rn.Pz{c, rest, b, +l, +cf, +t16}:
      match rest:
        case Con{x, tl}:
          match b:
            case Rn.Bt{+spec, +bp, +bp2, xs, +fd, +spec2, +bp3, t}:
              STC(c, x, tl, spec, bp, bp2, xs, fd, spec2, bp3, t, l, cf, t16, z, K, out, e, lim, e32, S, C, gl, Wt2, P, P2, P3, pb, hzP, hzQ, hzI)
        case Nil{}:
          match b:
            case Rn.Bt{+spec, +bp, +bp2, xs, +fd, +spec2, +bp3, t}:
              TJ(U32.is_le(Rn.cf_size(cf), bp), c, spec, bp, bp2, xs, fd, spec2, bp3, t, l, cf, t16, z, K, out, e, lim, e32, S, C, gl, Wt2, P, P2, P3, pb, {==}, hzP, hzQ, hzI)

# Exported: a going step's next, from the walk's facts at its bytes
def STJ(-xs: List<&1, C.Oc>, zz: Rn.Pz, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +S: Nat, +C: Nat, +gl: GL<z, K, out, e, lim, e32, S, C>, +Wt2: List<&2, U32>,
    +iv: Ldv.IV(Rn.SOut{Rn.Nx{xs, zz, Rr.RGo{}}}, S, C), +hzQ: Lrq.PZQ(zz, z), +hzI: Lrz.PZI(zz, Wt2, z, K, out, e, lim, e32))
    -> Sigma<&2, &2, Ldv.IX<Rn.next(zz), S, C>, _ => Sigma<&2, &2, Lrq.SPQ(Rn.next(zz), z), _ => Lrz.SPI(Rn.next(zz), Wt2, z, K, out, e, lim, e32)>>:
  match iv:
    case (+P, +i1):
      match i1:
        case (+P2, +i2):
          match i2:
            case (+P3, +i3):
              match i3:
                case (+pb, +hzP):
                  STJ0(zz, z, K, out, e, lim, e32, S, C, gl, Wt2, P, P2, P3, pb, hzP, hzQ, hzI)

# Exported: and the bytes written a suffix of the output's reverse (lpre's
# PZSB at the decoder's parts, the decoder matched once)
def STJX(-xs: List<&1, C.Oc>, zz: Rn.Pz, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +S: Nat, +C: Nat, +gl: GL<z, K, out, e, lim, e32, S, C>, +Wt2: List<&2, U32>,
    +iv: Ldv.IV(Rn.SOut{Rn.Nx{xs, zz, Rr.RGo{}}}, S, C), +hzQ: Lrq.PZQ(zz, z), +hzI: Lrz.PZI(zz, Wt2, z, K, out, e, lim, e32))
    -> Sigma<&2, &2, Sigma<&2, &2, Ldv.IX<Rn.next(zz), S, C>, _ => Sigma<&2, &2, Lrq.SPQ(Rn.next(zz), z), _ => Lrz.SPI(Rn.next(zz), Wt2, z, K, out, e, lim, e32)>>, _ => Ws.SFX(St.onto(out, []), Wt2)>:
  match zz:
    case Rn.Pz{c, rest, b, +l, +cf, +t16}:
      match b:
        case Rn.Bt{+spec, +bp, +bp2, xs2, +fd, +spec2, +bp3, t}:
          match iv:
            case (+P, +i1):
              match i1:
                case (+P2, +i2):
                  match i2:
                    case (+P3, +i3):
                      match i3:
                        case (+pb, +hzP):
                          (STJ0(Rn.Pz{c, rest, Rn.Bt{spec, bp, bp2, xs2, fd, spec2, bp3, t}, l, cf, t16}, z, K, out, e, lim, e32, S, C, gl, Wt2, P, P2, P3, pb, hzP, hzQ, hzI),
                           Lpre.PZSB(c, rest, spec, bp, bp2, xs2, fd, spec2, bp3, t, l, cf, t16, Wt2, z, K, out, e, lim, e32, hzI))

# The walk
# --------

def W2OF(-xs: List<&1, C.Oc>, -zz: Rn.Pz, +Wt: List<&2, U32>, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +i: Lrz.NXI(Rn.Nx{xs, zz, Rr.RGo{}}, Wt, z, K, out, e, lim, e32)) -> List<&2, U32>:
  match i:
    case (+l, +i1):
      match i1:
        case (+hx, +i2):
          match i2:
            case (+W2, +i3):
              W2

def PZOF(-xs: List<&1, C.Oc>, -zz: Rn.Pz, +Wt: List<&2, U32>, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +i: Lrz.NXI(Rn.Nx{xs, zz, Rr.RGo{}}, Wt, z, K, out, e, lim, e32)) -> Lrz.PZI(zz, W2OF(xs, zz, Wt, z, K, out, e, lim, e32, i), z, K, out, e, lim, e32):
  match i:
    case (+l, +i1):
      match i1:
        case (+hx, +i2):
          match i2:
            case (+W2, +i3):
              match i3:
                case (+ou, +pz):
                  pz

# the end's facts (a status not RGo)
def NXF(-xs: List<&1, C.Oc>, -zz: Rn.Pz, st: Rr.Rs, +Wt: List<&2, U32>, +z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +i: Lrz.NXI(Rn.Nx{xs, zz, st}, Wt, z, K, out, e, lim, e32), +hg: {Dv.going(st) == False{} : Bool}) -> Lrz.FINI(xs, zz, st, Wt, z, K, out, e, lim, e32):
  match st:
    case Rr.RGo{}:
      Arr.C1.Bool.clash.tf(Lrz.FINI(xs, zz, Rr.RGo{}, Wt, z, K, out, e, lim, e32), hg)
    case Rr.RFull{}:
      i
    case Rr.RIn{}:
      i
    case Rr.RDone{}:
      i
    case Rr.RBadCrc{}:
      i
    case Rr.RBadSize{}:
      i
    case Rr.RBadData{}:
      i

# Exported: the drive with the three facts at every node; Wt: the bytes
# written so far (lrz's, newest first); a step keeps NXI (its pieces l, the
# bytes after them Wt2 = W2OF(..), the decoder's PZI at Wt2)
type JC<-z: List<&2, U32>, -s: Rn.Sp, -got: List<&2, U32>, -en: Dv.End, -Wt: List<&2, U32>, -K: R4.Km, -out: List<&2, U32>, -e: Nat, -lim: U32, -e32: Nat, -S: Nat, -C: Nat> is Type:
  JRead{-w: Rn.Pw, hs: {s == Rn.SIn{w} : Rn.Sp}, iv: Ldv.IV(Rn.SIn{w}, S, C), q: Lrq.PWQ(w, z), i: Lrz.PWI(w, Wt, z, K, out, e, lim, e32), d: JC<z, Dv.ask(Rn.want(w), z), got, en, Wt, K, out, e, lim, e32, S, C>}
  JStep{xs: List<&1, C.Oc>, -p: Rn.Pz, hs: {s == Rn.SOut{Rn.Nx{xs, p, Rr.RGo{}}} : Rn.Sp}, iv: Ldv.IV(Rn.SOut{Rn.Nx{xs, p, Rr.RGo{}}}, S, C), q: Lrq.PZQ(p, z),
    i: Lrz.NXI(Rn.Nx{xs, p, Rr.RGo{}}, Wt, z, K, out, e, lim, e32), o2: List<&2, U32>, d: JC<z, Rn.next(p), o2, en, W2OF(xs, p, Wt, z, K, out, e, lim, e32, i), K, out, e, lim, e32, S, C>,
    ho: {got == List.append(&2, U32, Dv.oc_bytes(xs), o2) : List<&2, U32>}}
  JLast{xs: List<&1, C.Oc>, -p: Rn.Pz, -st: Rr.Rs, hs: {s == Rn.SOut{Rn.Nx{xs, p, st}} : Rn.Sp}, iv: Ldv.IV(Rn.SOut{Rn.Nx{xs, p, st}}, S, C), q: Lrq.PZQ(p, z),
    i: Lrz.NXI(Rn.Nx{xs, p, st}, Wt, z, K, out, e, lim, e32), fi: Lrz.FINI(xs, p, st, Wt, z, K, out, e, lim, e32), hg: {Dv.going(st) == False{} : Bool}, ho: {got == Dv.oc_bytes(xs) : List<&2, U32>}, he: {en == Dv.Stop{st} : Dv.End}}
  JCut{sv: Ws.SFX(St.onto(out, []), Wt), ho: {got == [] : List<&2, U32>}, he: {en == Dv.Failed{} : Dv.End}}

# Exported: the walk, node by node, from the three facts at the drive's
# first answer
def JWALK(+z: List<&2, U32>, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +S: Nat, +C: Nat, +gl: GL<z, K, out, e, lim, e32, S, C>, -s: Rn.Sp, -got: List<&2, U32>, -en: Dv.End, d: Dv.Drive<z, s, got, en>, +Wt: List<&2, U32>, +tr4: Sigma<&2, &2, Sigma<&2, &2, Ldv.IX<s, S, C>, _ => Sigma<&2, &2, Lrq.SPQ(s, z), _ => Lrz.SPI(s, Wt, z, K, out, e, lim, e32)>>, _ => Ws.SFX(St.onto(out, []), Wt)>)
    -> JC<z, s, got, en, Wt, K, out, e, lim, e32, S, C>:
  match d:
    case Dv.Read{w, +hs, d2}:
      match tr4:
        case (+tr, +sv):
          match tr:
            case (+ix, +r1):
              match r1:
                case (+q, +i):
                  JRead{w, hs, Ldv.IXI(w, S, C, (%hs : Ldv.IX<_, S, C>; ix)), (%hs : Lrq.SPQ(_, z); q), (%hs : Lrz.SPI(_, Wt, z, K, out, e, lim, e32); i),
                        JWALK(z, K, out, e, lim, e32, S, C, gl, Dv.ask(Rn.want(w), z), got, en, d2, Wt,
                          (RDJ(w, z, K, out, e, lim, e32, S, C, gl, Wt, Ldv.IXI(w, S, C, (%hs : Ldv.IX<_, S, C>; ix)), (%hs : Lrq.SPQ(_, z); q), (%hs : Lrz.SPI(_, Wt, z, K, out, e, lim, e32); i)), sv))}
    case Dv.Step{xs, p, +hs, +o2, d2, +ho}:
      match tr4:
        case (+tr, +sv):
          match tr:
            case (+ix, +r1):
              match r1:
                case (+q, +i):
                  JStep{xs, p, hs, Ldv.IXO(xs, p, Rr.RGo{}, S, C, (%hs : Ldv.IX<_, S, C>; ix)), (%hs : Lrq.SPQ(_, z); q), (%hs : Lrz.SPI(_, Wt, z, K, out, e, lim, e32); i), o2,
                        JWALK(z, K, out, e, lim, e32, S, C, gl, Rn.next(p), o2, en, d2, W2OF(xs, p, Wt, z, K, out, e, lim, e32, (%hs : Lrz.SPI(_, Wt, z, K, out, e, lim, e32); i)),
                          STJX(xs, p, z, K, out, e, lim, e32, S, C, gl, W2OF(xs, p, Wt, z, K, out, e, lim, e32, (%hs : Lrz.SPI(_, Wt, z, K, out, e, lim, e32); i)), Ldv.IXO(xs, p, Rr.RGo{}, S, C, (%hs : Ldv.IX<_, S, C>; ix)), (%hs : Lrq.SPQ(_, z); q),
                            PZOF(xs, p, Wt, z, K, out, e, lim, e32, (%hs : Lrz.SPI(_, Wt, z, K, out, e, lim, e32); i)))), ho}
    case Dv.Last{xs, p, st, +hs, +hg, +ho, +he}:
      match tr4:
        case (+tr, +sv):
          match tr:
            case (+ix, +r1):
              match r1:
                case (+q, +i):
                  JLast{xs, p, st, hs, Ldv.IXO(xs, p, st, S, C, (%hs : Ldv.IX<_, S, C>; ix)), (%hs : Lrq.SPQ(_, z); q), (%hs : Lrz.SPI(_, Wt, z, K, out, e, lim, e32); i),
                        NXF(xs, p, st, Wt, z, K, out, e, lim, e32, (%hs : Lrz.SPI(_, Wt, z, K, out, e, lim, e32); i), hg), hg, ho, he}
    case Dv.Cut{+ho, +he}:
      match tr4:
        case (+tr, +sv):
          JCut{sv, ho, he}

# Exported: from the decoder's start on z (Dv.begin; S = |z| as U32, no
# bytes written; gf: the start's settings, lrz's GF)
def JSTART(+tout: U32, +k: U32, -got: List<&2, U32>, -en: Dv.End, +K: R4.Km, +out: List<&2, U32>, +e: Nat, +lim: U32, +e32: Nat, +z: List<&2, U32>, +C: Nat,
    +gl: GL<z, K, out, e, lim, e32, U32.to_nat(BL.len(z)), C>, +gf: Lrz.GF(Rn.Cf{BL.len(z), 130048, D.pick(U32.is_eq(k, 0), 1, k)}, z), d: Dv.Drive<z, Dv.begin(z, tout, k), got, en>)
    -> JC<z, Dv.begin(z, tout, k), got, en, [], K, out, e, lim, e32, U32.to_nat(BL.len(z)), C>:
  JWALK(z, K, out, e, lim, e32, U32.to_nat(BL.len(z)), C, gl, Dv.begin(z, tout, k), got, en, d, [],
    (STJ0(Rn.start(BL.len(z), tout, k), z, K, out, e, lim, e32, U32.to_nat(BL.len(z)), C, gl, [], 0n, 0n, 0n, Lb.PB0(U32.to_nat(BL.len(z)), C),
      Lb2.START(BL.len(z), tout, k), Lrq.STARTQ(BL.len(z), tout, k, z), (gf, Lrz.QA{{==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}})), Lpre.SNIL(St.onto(out, []))))

def main() -> Unit:
  Unit{}
