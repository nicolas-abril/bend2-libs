# The batches a drive reads (PAR-PLAN.md 12, xpb 53's task 1): every read
# answered with z's bytes (par/drive.bend's slice) is lvw1's view vwa at
# d = 17 (SLV), so the regions a batch's reads gather (Rq's got, newest
# first) are lvw3's rtq of the batch's positions bps, and the tree run_b
# decodes is lvw3's model (TQ's TB); the batch the chain goes through next
# (Bt's xs) is then lvw3's BATCHK list of lrg's views (DEC, XQ's XB). The
# start's record holds no batch (XN) and a dummy region (TD) whose decode
# the chain gets first (XD; its decode is never evaluated). PZQ / PWQ /
# SPQ are these facts at run.bend's answers: NEXTQ keeps them over a step,
# FEDQ over a read the drive answers, STARTQ at the start; QWALK / QSTART
# walk a Dv.Drive with them at every node (DQ, beside ldrv's DC). No law.
import Base
import ../../../deflate/deflate.bend as D
import ../../../deflate/wdrive.bend as Wd
import ../../../deflate/window.bend as W
import ../../../deflate/proof/wput.bend as Wp
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/nat.bend as Nt
import ../../../proof-kit/lists.bend as Lk
import ../../../proof-kit/packed.bend as Pk
import ../../../byte-words/lists.bend as BL
import ../../../gzip-frame/reader.bend as Rr
import ../../plan.bend as Pl
import ../chain.bend as C
import ../run.bend as Rn
import ../drive.bend as Dv
import ./lrg.bend as Lrg
import ./lvw0.bend as Lw0
import ./lvw1.bend as Lw1
import ./lvw2.bend as Lw2
import ./lvw3.bend as Lw3
import ./lvw4.bend as Lw4
import ./lbt.bend as Lb
import ./lbt2.bend as Lb2

# A read's array
# --------------

def TK0(l: List<&2, U32>) -> {List.take(&2, U32, l, 0n) == [] : List<&2, U32>}:
  match l:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      {==}

# a prefix of n is at most n long
def LTK(l: List<&2, U32>, n: Nat) -> {Nat.is_lt(Pk.lenn(List.take(&2, U32, l, n)), 1n+n) == True{} : Bool}:
  match l:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      match n:
        case 0n:
          {==}
        case 1n+(+m):
          LTK(t, m)

# z's n bytes from p, in 2^17 words
def LWB(+z: List<&2, U32>, +P: Nat, +N: Nat, +h: {Nat.is_lt(N, Lk.Bd(17n)) == True{} : Bool})
    -> {Nat.is_lt(Pk.lenn(Lk.rev_onto(List.take(&2, U32, List.drop(&2, U32, z, P), N), [])), Lk.Bd(17n)) == True{} : Bool}:
  +X = List.take(&2, U32, List.drop(&2, U32, z, P), N)
  Nt.lt.rw(Pk.lenn(Lk.rev_onto(X, [])), Pk.lenn(X), Lk.Bd(17n), Lk.ro.len0(X), Nt.le.lt(Pk.lenn(X), N, Lk.Bd(17n), LTK(List.drop(&2, U32, z, P), N), h))

# put_bytes into run.bend's view
def Pb(+l: List<&2, U32>) -> Array<U32>:
  Wd.put_bytes(l, Rn.view(), 0)

def Wd0() -> Array<U32>:
  Wd.put_bytes([], Rn.view(), 0)

# the empty read: a fresh view, wherever it is from
def SL0(+z: List<&2, U32>, +p: U32) -> {Dv.slice(z, 0, 0) == Lw1.vwa(z, p, 0, 17n) : Array<U32>}:
  +P = U32.to_nat(p)
  Equal.trans(Array<U32>, Dv.slice(z, 0, 0), Wd0(), Lw1.vwa(z, p, 0, 17n),
    Equal.cong(List<&2, U32>, Array<U32>, l => Pb(l), List.take(&2, U32, List.drop(&2, U32, z, 0n), 0n), [], TK0(List.drop(&2, U32, z, 0n))),
    Equal.trans(Array<U32>, Wd0(), Arr.AR.toArr(Pk.packr(17n, [])), Lw1.vwa(z, p, 0, 17n), Wp.PB0([], 17n, {==}, {==}, {==}),
      Equal.cong(List<&2, U32>, Array<U32>, l => Arr.AR.toArr(Pk.packr(17n, Lk.rev_onto(l, []))), [], List.take(&2, U32, List.drop(&2, U32, z, P), 0n), Equal.sym(List<&2, U32>, List.take(&2, U32, List.drop(&2, U32, z, P), 0n), [], TK0(List.drop(&2, U32, z, P))))))

# a read of n > 0 bytes from p
def SLN(+z: List<&2, U32>, +p: U32, +n: U32, +h: {Nat.is_lt(U32.to_nat(n), Lk.Bd(17n)) == True{} : Bool}) -> {Dv.slice(z, p, n) == Lw1.vwa(z, p, n, 17n) : Array<U32>}:
  Wp.PB0(List.take(&2, U32, List.drop(&2, U32, z, U32.to_nat(p)), U32.to_nat(n)), 17n, {==}, {==}, LWB(z, U32.to_nat(p), U32.to_nat(n), h))

def SLV.c(c: Bool, +z: List<&2, U32>, +p: U32, +n: U32, +hc: {U32.is_eq(n, 0) == c : Bool}, +h: {Nat.is_lt(U32.to_nat(n), Lk.Bd(17n)) == True{} : Bool})
    -> {Dv.slice(z, D.pick(c, 0, p), n) == Lw1.vwa(z, p, n, 17n) : Array<U32>}:
  match c:
    case True{}:
      (%Equal.sym(U32, n, 0, Nt.ueq(n, 0, hc)) : {Dv.slice(z, 0, _) == Lw1.vwa(z, p, _, 17n) : Array<U32>}; SL0(z, p))
    case False{}:
      SLN(z, p, n, h)

# Exported: the drive's read of n bytes at p (want's: from 0 if n = 0) is
# lvw1's view of them at d = 17
def SLV(+z: List<&2, U32>, +p: U32, +n: U32, +h: {Nat.is_lt(U32.to_nat(n), Lk.Bd(17n)) == True{} : Bool}) -> {Dv.slice(z, D.pick(U32.is_eq(n, 0), 0, p), n) == Lw1.vwa(z, p, n, 17n) : Array<U32>}:
  SLV.c(U32.is_eq(n, 0), z, p, n, {==}, h)

# a view of run.bend's is less than 2^19 bytes
def VNB(+size: U32, +look: U32, +cs: U32, +p: U32, +cr: Lw4.CR<cs>, +hl: {look == 130048 : U32}) -> {Nat.is_lt(U32.to_nat(Rn.vw_n(size, look, cs, p)), Lk.Bd(17n)) == True{} : Bool}:
  Nt.le.lt(U32.to_nat(Rn.vw_n(size, look, cs, p)), U32.to_nat((cs + look : U32)), Lk.Bd(17n), Lw0.VNA(size, look, cs, p), Nt.le.lt(U32.to_nat((cs + look : U32)), Nat.add(U32.to_nat((cs + look : U32)), 15n), Lk.Bd(17n), Nt.le.addr(U32.to_nat((cs + look : U32)), 15n),
    (%Equal.sym(U32, look, 130048, hl) : {Nat.is_lt(Nat.add(U32.to_nat((cs + _ : U32)), 15n), Lk.Bd(17n)) == True{} : Bool}; Lw4.HC1(cs, cr))))

# The batch records
# -----------------

# the start's dummy region
def t0() -> C.Rt:
  C.RLeaf{C.Rg{C.Vw{Array.new(U32, 4n, 0), 0, 0, False{}, 0}, 0, 0}}

# Exported: the regions of a batch decoded, as the chain gets them
def dec(t: C.Rt) -> List<&1, C.Sx>:
  Lw3.fsl(Rn.found(C.st_list(C.specs(t, 16384n, C.E0()), []), 0n, 0n, []))

# Exported: the end of n regions of cs bytes from p (where the batch after
# them starts)
def bnd(n: Nat, +cs: U32, +p: U32) -> U32:
  match n:
    case 0n:
      p
    case 1n+j:
      bnd(j, cs, (p + cs : U32))

# Exported: the batch the chain goes through next: none (the start's), the
# start's dummy region decoded (kept behind t: its decode is not
# evaluated), or run.bend's batch of nreg regions of cs
# bytes from p (keys: find's), as lrg's views; p2: where the next batch
# starts (the batch's end; 0 for the start's)
type XQ<-xs: List<&1, C.Sx>, -z: List<&2, U32>, -spec: Bool, -size: U32, -look: U32, -k: U32, -p: U32, -p2: U32> is Data:
  XN{hx: {xs == [] : List<&1, C.Sx>}, h0: {p == 0 : U32}, h1: {p2 == 0 : U32}}
  XD{-t: C.Rt, ht: {t == t0() : C.Rt}, hx: {xs == dec(t) : List<&1, C.Sx>}, h0: {p == 0 : U32}, h1: {p2 == 0 : U32}}
  XB{cs: U32, cr: Lw4.CR<cs>, hx: {xs == Lrg.vsxs(z, Lw2.bvs(Lw2.kys(Rn.nreg(size, cs, k), z, spec, size, look, cs, p, 17n), spec, size, look, cs, p, 17n), 16384n, C.E0()) : List<&1, C.Sx>}, he: {p2 == bnd(Rn.nreg(size, cs, k), cs, p) : U32}}

# Exported: the batch decoded beside the chain: the start's dummy region,
# or run.bend's batch of nreg regions of cs bytes from p, as lvw3's model;
# p2: its end
type TQ<-t: C.Rt, -z: List<&2, U32>, -spec: Bool, -size: U32, -look: U32, -k: U32, -p: U32, -p2: U32> is Data:
  TD{ht: {t == t0() : C.Rt}, h0: {p == 0 : U32}, h1: {p2 == 0 : U32}}
  TB{cs: U32, cr: Lw4.CR<cs>, ht: {t == Rn.rt_tree(32n, Lw3.rtq(z, spec, size, look, cs, 17n, Lw3.bps(Rn.nreg(size, cs, k), cs, p))) : C.Rt}, he: {p2 == bnd(Rn.nreg(size, cs, k), cs, p) : U32}}

# nreg is a U32's count (2^32 behind e)
def NRE(+size: U32, +cs: U32, +k: U32, +e: Nat, +he: {e == 32n : Nat}) -> {Nat.is_lt(Rn.nreg(size, cs, k), 1n+Arr.AR.P2(e)) == True{} : Bool}:
  +K = U32.to_nat(k)
  Nt.le.trans(Rn.nreg(size, cs, k), 1n+K, Arr.AR.P2(e), Lb.NR.k(size, cs, k), Lw4.TOP2(K, e, (%Equal.sym(Nat, e, 32n, he) : {Nat.is_lt(U32.to_nat(k), Arr.C4.Nat.up(_, 1n)) == True{} : Bool}; Nt.u.val(k))))

def NRK(+size: U32, +cs: U32, +k: U32, +e: Nat, +he: {e == 32n : Nat}) -> {Nat.is_lt(Rn.nreg(size, cs, k), 1n+Arr.AR.P2(32n)) == True{} : Bool}:
  (%he : {Nat.is_lt(Rn.nreg(size, cs, k), 1n+Arr.AR.P2(_)) == True{} : Bool}; NRE(size, cs, k, e, he))

# Exported: a batch decoded is the next one the chain goes through
def DEC(-t: C.Rt, +z: List<&2, U32>, +spec: Bool, +size: U32, +look: U32, +k: U32, +p: U32, +p2: U32, +tq: TQ<t, z, spec, size, look, k, p, p2>) -> XQ<dec(t), z, spec, size, look, k, p, p2>:
  match tq:
    case TD{+ht, +h0, +h1}:
      XD{t, ht, {==}, h0, h1}
    case TB{+cs, +cr, +ht, +he}:
      +n = Rn.nreg(size, cs, k)
      XB{cs, cr, Equal.trans(List<&1, C.Sx>, dec(t), dec(Rn.rt_tree(32n, Lw3.rtq(z, spec, size, look, cs, 17n, Lw3.bps(n, cs, p)))), Lrg.vsxs(z, Lw2.bvs(Lw2.kys(n, z, spec, size, look, cs, p, 17n), spec, size, look, cs, p, 17n), 16384n, C.E0()),
        Equal.cong(C.Rt, List<&1, C.Sx>, x => dec(x), t, Rn.rt_tree(32n, Lw3.rtq(z, spec, size, look, cs, 17n, Lw3.bps(n, cs, p))), ht),
        Lw3.BATCHK(n, z, spec, size, look, cs, 17n, 16384n, C.E0(), p, NRK(size, cs, k, 32n, {==}), Lb.NR.lo(size, cs, k))), he}

# Exported: a batch record's facts (xs: the batch from p to p2; t: the
# batch from p2 to p3)
def BQ(b: Rn.Bt, +z: List<&2, U32>, +size: U32, +look: U32, +k: U32) -> Data:
  match b:
    case Rn.Bt{+spec, +p, +p2, xs, fd, +spec2, +p3, t}:
      Sigma<&2, &2, XQ<xs, z, spec, size, look, k, p, p2>, _ => TQ<t, z, spec2, size, look, k, p2, p3>>

# Exported: and the decoder's settings'
def PQ(b: Rn.Bt, +cf: Rn.Cf, +z: List<&2, U32>) -> Data:
  Sigma<&2, &2, {Rn.cf_look(cf) == 130048 : U32}, _ => BQ(b, z, Rn.cf_size(cf), Rn.cf_look(cf), Rn.cf_k(cf))>

# Exported: a decoder between two steps
def PZQ(zz: Rn.Pz, +z: List<&2, U32>) -> Data:
  match zz:
    case Rn.Pz{c, rest, b, l, +cf, t16}:
      PQ(b, cf, z)

def NXQ(n: Rn.Nx, +z: List<&2, U32>) -> Data:
  match n:
    case Rn.Nx{xs, zz, st}:
      PZQ(zz, z)

# Exported: a batch's reads under way: the regions read (got, newest first)
# onto those of the 1 + left reads to come, from p, are the batch's rtq,
# and the reads to come end where the batch does
def PWQ(w: Rn.Pw, +z: List<&2, U32>) -> Data:
  match w:
    case Rn.Pw{c, b, st, tot0, +cf, t16, rq}:
      match b:
        case Rn.Bt{+bspec, +bp, +bp2, xs, fd, +bspec2, +bp3, t}:
          match rq:
            case Rn.Rq{+spec, +cs, +q3, got, +p, +left}:
              Sigma<&2, &2, PQ(Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, cf, z), _ => Sigma<&2, &2, Lw4.CR<cs>, _ => Sigma<&2, &2, {q3 == bp3 : U32}, _ =>
              Sigma<&2, &2, {Rn.rt_leaves(got, Lw3.rtq(z, spec, Rn.cf_size(cf), Rn.cf_look(cf), cs, 17n, Lw3.bps(1n+left, cs, p))) == Lw3.rtq(z, spec, Rn.cf_size(cf), Rn.cf_look(cf), cs, 17n, Lw3.bps(Rn.nreg(Rn.cf_size(cf), cs, Rn.cf_k(cf)), cs, q3)) : List<&1, C.Rt>}, _ =>
              {bnd(1n+left, cs, p) == bnd(Rn.nreg(Rn.cf_size(cf), cs, Rn.cf_k(cf)), cs, q3) : U32}>>>>

# Exported: run.bend's answer
def SPQ(s: Rn.Sp, +z: List<&2, U32>) -> Data:
  match s:
    case Rn.SOut{n}:
      NXQ(n, z)
    case Rn.SIn{w}:
      PWQ(w, z)

# A step's bytes
# --------------

def MOREQ(+cf: Rn.Cf, r: C.Cr, -b: Rn.Bt, -l: Rn.Lp, +t16: Nat, +z: List<&2, U32>, +hz: PQ(b, cf, z)) -> NXQ(Rn.more(r, b, l, cf, t16), z):
  match r:
    case C.Cr{c, +base, rest, h}:
      match c:
        case C.Ch{rd, +em, out}:
          match rd:
            case Rr.Rd{zr, +crc, +cnt, +tot, +from, at, +eof, st}:
              hz

def LASTQ(+cf: Rn.Cf, c: C.Cb, -b: Rn.Bt, -l: Rn.Lp, +t16: Nat, +z: List<&2, U32>, +hz: PQ(b, cf, z)) -> NXQ(Rn.last(c, b, l, cf, t16), z):
  match c:
    case C.Cb{ch, +base}:
      match ch:
        case C.Ch{rd, +em, xs}:
          match rd:
            case Rr.Rd{zr, +crc, +cnt, +tot, +from, at, +eof, st}:
              match zr:
                case W.Wz{br, out, +pos, ph, last}:
                  hz

# the batch's bytes after its last read: the chain's batch is the one
# decoded before (hx), the one read is the tree t3 (ht)
def NXTQ(+cf: Rn.Cf, r1: C.Cb & U32, n: List<&1, C.Sx> & Pl.Found, -rest: List<&1, C.Sx>, +t16: Nat, +st: Pl.PSt, +spec: Bool, +p: U32, +p2: U32, +tot0: U32, +spec2: Bool, +p3: U32, +spec3: Bool, +p4: U32, -t3: C.Rt,
    +z: List<&2, U32>, +hl: {Rn.cf_look(cf) == 130048 : U32}, +hx: XQ<Lw3.fsl(n), z, spec2, Rn.cf_size(cf), Rn.cf_look(cf), Rn.cf_k(cf), p2, p3>, +ht: TQ<t3, z, spec3, Rn.cf_size(cf), Rn.cf_look(cf), Rn.cf_k(cf), p3, p4>)
    -> NXQ(Rn.nx_tot(r1, n, rest, cf, t16, st, spec, p, p2, tot0, spec2, p3, spec3, p4, t3), z):
  match r1:
    case (cb, +tot):
      match cb:
        case C.Cb{ch, +base}:
          match ch:
            case C.Ch{rd, +em, out}:
              match n:
                case (xs, +fd):
                  (hl, (hx, ht))

def snd2(r: C.Cr & C.St) -> C.St:
  match r:
    case (a, b):
      b

def NXBQ(+cf: Rn.Cf, r: C.Cr & C.St, +t16: Nat, +st: Pl.PSt, +spec: Bool, +p: U32, +p2: U32, +tot0: U32, +spec2: Bool, +p3: U32, +spec3: Bool, +p4: U32, -t3: C.Rt,
    +z: List<&2, U32>, +hl: {Rn.cf_look(cf) == 130048 : U32}, +hx: XQ<Lw3.fsl(Rn.found(C.st_list(snd2(r), []), 0n, 0n, [])), z, spec2, Rn.cf_size(cf), Rn.cf_look(cf), Rn.cf_k(cf), p2, p3>, +ht: TQ<t3, z, spec3, Rn.cf_size(cf), Rn.cf_look(cf), Rn.cf_k(cf), p3, p4>)
    -> NXQ(Rn.nx_both(r, cf, t16, st, spec, p, p2, tot0, spec2, p3, spec3, p4, t3), z):
  match r:
    case (cr, t):
      match cr:
        case C.Cr{c, +base, rest, h}:
          NXTQ(cf, Rn.total(C.Cb{c, base}), Rn.found(C.st_list(t, []), 0n, 0n, []), rest, t16, st, spec, p, p2, tot0, spec2, p3, spec3, p4, t3, z, hl, hx, ht)

# A step
# ------

# the first read asked (n = 1 + L reads)
def ASKDQ(n: Nat, -c: C.Cb, +bspec: Bool, +bp: U32, +bp2: U32, -xs: List<&1, C.Sx>, +fd: Pl.Found, +bspec2: Bool, +bp3: U32, -t: C.Rt, +st: Pl.PSt, +tot0: U32, +cf: Rn.Cf, +t16: Nat, +spec: Bool, +cs: U32, +z: List<&2, U32>,
    +L: Nat, +e: {n == 1n+L : Nat}, +hn: {Rn.nreg(Rn.cf_size(cf), cs, Rn.cf_k(cf)) == 1n+L : Nat}, +hb: PQ(Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, cf, z), +cr: Lw4.CR<cs>)
    -> SPQ(Rn.asked(n, c, Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, st, tot0, cf, t16, spec, cs, bp3, [], bp3), z):
  match n:
    case 0n:
      Nt.lt0.no(SPQ(Rn.asked(0n, c, Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, st, tot0, cf, t16, spec, cs, bp3, [], bp3), z), L, (%Equal.sym(Nat, 0n, 1n+L, e) : {Nat.is_lt(L, _) == True{} : Bool}; Nt.lt.self(L)))
    case 1n+(+l):
      +hl2 = Equal.cong(Nat, Nat, x => Nt.prd(x), 1n+l, 1n+L, e)
      +NR = Rn.nreg(Rn.cf_size(cf), cs, Rn.cf_k(cf))
      +hlN = Equal.trans(Nat, 1n+l, 1n+L, NR, Equal.cong(Nat, Nat, x => 1n+x, l, L, hl2), Equal.sym(Nat, NR, 1n+L, hn))
      (hb, (cr, ({==}, (Equal.cong(Nat, List<&1, C.Rt>, x => Lw3.rtq(z, spec, Rn.cf_size(cf), Rn.cf_look(cf), cs, 17n, Lw3.bps(x, cs, bp3)), 1n+l, NR, hlN),
        Equal.cong(Nat, U32, x => bnd(x, cs, bp3), 1n+l, NR, hlN)))))

# a batch's reads asked (go)
def GOQ(+cf: Rn.Cf, b: Rn.Bt, s: Pl.Step, -c: C.Cb, +t16: Nat, +tot0: U32, +z: List<&2, U32>, +hb: PQ(b, cf, z)) -> SPQ(Rn.go(b, s, c, cf, t16, tot0), z):
  match b:
    case Rn.Bt{+spec, +p, +p2, xs, +fd, +spec2, +p3, t}:
      match s:
        case Pl.Step{+bt, +st}:
          +cs = Rn.cs_of(t16, bt)
          +NR = Rn.nreg(Rn.cf_size(cf), cs, Rn.cf_k(cf))
          +e = Lb2.PRE(NR, Lb.NR.lo(Rn.cf_size(cf), cs, Rn.cf_k(cf)))
          ASKDQ(NR, c, spec, p, p2, xs, fd, spec2, p3, t, st, tot0, cf, t16, Pl.Batch.spec(bt) && U32.is_lt(p3, Rn.cf_size(cf)), cs, z, Nat.sub(NR, 1n), e, e, hb, Lw4.CSB(t16, bt))

# the batch's end, or its next batch
def TURNQ(e: Bool, +cf: Rn.Cf, c: C.Cb, +spec: Bool, +p: U32, +p2: U32, xs: List<&1, C.Sx>, +fd: Pl.Found, +spec2: Bool, +p3: U32, t: C.Rt, l: Rn.Lp, +t16: Nat, +z: List<&2, U32>,
    +hz: PQ(Rn.Bt{spec, p, p2, xs, fd, spec2, p3, t}, cf, z))
    -> SPQ(Rn.turn(e, c, Rn.Bt{spec, p, p2, xs, fd, spec2, p3, t}, l, cf, t16), z):
  match e:
    case True{}:
      LASTQ(cf, c, Rn.Bt{spec, p, p2, xs, fd, spec2, p3, t}, l, t16, z, hz)
    case False{}:
      match l:
        case Rn.Lp{+st, +sn, +tot}:
          GOQ(cf, Rn.Bt{spec, p, p2, xs, fd, spec2, p3, t}, Pl.plan(t16, st, sn, fd), c, t16, tot, z, hz)

# Exported: a step from a decoder between two steps
def NEXTQ(zz: Rn.Pz, +z: List<&2, U32>, +hz: PZQ(zz, z)) -> SPQ(Rn.next(zz), z):
  match zz:
    case Rn.Pz{c, rest, b, l, +cf, +t16}:
      match rest:
        case Con{x, t}:
          MOREQ(cf, Rn.run(Con{x, t}, c, Rn.fuel_of(cf)), b, l, t16, z, hz)
        case Nil{}:
          match b:
            case Rn.Bt{+spec, +p, +p2, xs, +fd, +spec2, +p3, t}:
              TURNQ(U32.is_le(Rn.cf_size(cf), p), cf, c, spec, p, p2, xs, fd, spec2, p3, t, l, t16, z, hz)

# Exported: the decoder at its start
def STARTQ(+m: U32, +tout: U32, +k: U32, +z: List<&2, U32>) -> PZQ(Rn.start(m, tout, k), z):
  ({==}, (XN{{==}, {==}, {==}}, TD{{==}, {==}, {==}}))

# A read
# ------

# a read with reads left: the next one, its region in got
def FED1Q(+l2: Nat, -c: C.Cb, +bspec: Bool, +bp: U32, +bp2: U32, -xs: List<&1, C.Sx>, +fd: Pl.Found, +bspec2: Bool, +bp3: U32, -t: C.Rt, +st: Pl.PSt, +tot0: U32, +cf: Rn.Cf, +t16: Nat,
    +spec: Bool, +cs: U32, +q3: U32, -got: List<&1, C.Rg>, +p: U32, +z: List<&2, U32>,
    +h: PWQ(Rn.Pw{c, Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, st, tot0, cf, t16, Rn.Rq{spec, cs, q3, got, p, 1n+l2}}, z))
    -> SPQ(Rn.asked(1n+l2, c, Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, st, tot0, cf, t16, spec, cs, q3, Con{Rn.region(spec, Rn.cf_size(cf), cs, p, Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p), Dv.slice(z, D.pick(U32.is_eq(Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p), 0), 0, p), Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p))), got}, (p + cs : U32)), z):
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
                    +VN = Rn.vw_n(size, look, cs, p)
                    ((hl, hbq), (cr, (hq, (Equal.trans(List<&1, C.Rt>, Rn.rt_leaves(got, Con{C.RLeaf{Rn.region(spec, size, cs, p, VN, Dv.slice(z, D.pick(U32.is_eq(VN, 0), 0, p), VN))}, Lw3.rtq(z, spec, size, look, cs, 17n, Lw3.bps(1n+l2, cs, (p + cs : U32)))}), Rn.rt_leaves(got, Con{C.RLeaf{Rn.region(spec, size, cs, p, VN, Lw1.vwa(z, p, VN, 17n))}, Lw3.rtq(z, spec, size, look, cs, 17n, Lw3.bps(1n+l2, cs, (p + cs : U32)))}), Lw3.rtq(z, spec, size, look, cs, 17n, Lw3.bps(Rn.nreg(size, cs, Rn.cf_k(cf)), cs, q3)),
                      Equal.cong(Array<U32>, List<&1, C.Rt>, a => Rn.rt_leaves(got, Con{C.RLeaf{Rn.region(spec, size, cs, p, VN, a)}, Lw3.rtq(z, spec, size, look, cs, 17n, Lw3.bps(1n+l2, cs, (p + cs : U32)))}), Dv.slice(z, D.pick(U32.is_eq(VN, 0), 0, p), VN), Lw1.vwa(z, p, VN, 17n), SLV(z, p, VN, VNB(size, look, cs, p, cr, hl))),
                      eq), eb))))

# a batch's last read: the chain goes through the batch decoded before
# (DEC of the record's TQ), the batch read is the tree run_b decodes
def FED0Q(c: C.Cb, +bspec: Bool, +bp: U32, +bp2: U32, xs: List<&1, C.Sx>, +fd: Pl.Found, +bspec2: Bool, +bp3: U32, t: C.Rt, +st: Pl.PSt, +tot0: U32, +cf: Rn.Cf, +t16: Nat,
    +spec: Bool, +cs: U32, +q3: U32, -got: List<&1, C.Rg>, +p: U32, +z: List<&2, U32>,
    +h: PWQ(Rn.Pw{c, Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, st, tot0, cf, t16, Rn.Rq{spec, cs, q3, got, p, 0n}}, z))
    -> SPQ(Rn.asked(0n, c, Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, st, tot0, cf, t16, spec, cs, q3, Con{Rn.region(spec, Rn.cf_size(cf), cs, p, Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p), Dv.slice(z, D.pick(U32.is_eq(Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p), 0), 0, p), Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p))), got}, (p + cs : U32)), z):
  match h:
    case (+hb, +r2):
      match hb:
        case (+hl, +hbq):
          match hbq:
            case (+hxs, +htq):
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
                          Equal.cong(Array<U32>, List<&1, C.Rt>, a => Rn.rt_leaves(got, [C.RLeaf{Rn.region(spec, size, cs, p, VN, a)}]), Dv.slice(z, D.pick(U32.is_eq(VN, 0), 0, p), VN), Lw1.vwa(z, p, VN, 17n), SLV(z, p, VN, VNB(size, look, cs, p, cr, hl))),
                          eq)
                        +e2 = Equal.trans(List<&1, C.Rt>, Rn.rt_leaves(got, [C.RLeaf{Rn.region(spec, size, cs, p, VN, Dv.slice(z, D.pick(U32.is_eq(VN, 0), 0, p), VN))}]), Lw3.rtq(z, spec, size, look, cs, 17n, Lw3.bps(NR, cs, q3)), Lw3.rtq(z, spec, size, look, cs, 17n, Lw3.bps(NR, cs, bp3)), e1,
                          Equal.cong(U32, List<&1, C.Rt>, q => Lw3.rtq(z, spec, size, look, cs, 17n, Lw3.bps(NR, cs, q)), q3, bp3, hq))
                        NXBQ(cf, Rn.both(xs, c, Rn.fuel_of(cf), t), t16, st, bspec, bp, bp2, tot0, bspec2, bp3, spec, (p + cs : U32), Rn.rt_tree(32n, Rn.rt_leaves(Con{Rn.region(spec, size, cs, p, VN, Dv.slice(z, D.pick(U32.is_eq(VN, 0), 0, p), VN)), got}, [])), z, hl,
                          DEC(t, z, bspec2, size, look, k, bp2, bp3, htq),
                          TB{cs, cr, Equal.cong(List<&1, C.Rt>, C.Rt, l => Rn.rt_tree(32n, l), Rn.rt_leaves(got, [C.RLeaf{Rn.region(spec, size, cs, p, VN, Dv.slice(z, D.pick(U32.is_eq(VN, 0), 0, p), VN))}]), Lw3.rtq(z, spec, size, look, cs, 17n, Lw3.bps(NR, cs, bp3)), e2),
                          Equal.trans(U32, (p + cs : U32), bnd(NR, cs, q3), bnd(NR, cs, bp3), eb, Equal.cong(U32, U32, q => bnd(NR, cs, q), q3, bp3, hq))})

def FED2Q(left: Nat, c: C.Cb, +bspec: Bool, +bp: U32, +bp2: U32, xs: List<&1, C.Sx>, +fd: Pl.Found, +bspec2: Bool, +bp3: U32, t: C.Rt, +st: Pl.PSt, +tot0: U32, +cf: Rn.Cf, +t16: Nat,
    +spec: Bool, +cs: U32, +q3: U32, -got: List<&1, C.Rg>, +p: U32, +z: List<&2, U32>,
    +h: PWQ(Rn.Pw{c, Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, st, tot0, cf, t16, Rn.Rq{spec, cs, q3, got, p, left}}, z))
    -> SPQ(Rn.asked(left, c, Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, st, tot0, cf, t16, spec, cs, q3, Con{Rn.region(spec, Rn.cf_size(cf), cs, p, Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p), Dv.slice(z, D.pick(U32.is_eq(Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p), 0), 0, p), Rn.vw_n(Rn.cf_size(cf), Rn.cf_look(cf), cs, p))), got}, (p + cs : U32)), z):
  match left:
    case 0n:
      FED0Q(c, bspec, bp, bp2, xs, fd, bspec2, bp3, t, st, tot0, cf, t16, spec, cs, q3, got, p, z, h)
    case 1n+(+l2):
      FED1Q(l2, c, bspec, bp, bp2, xs, fd, bspec2, bp3, t, st, tot0, cf, t16, spec, cs, q3, got, p, z, h)

# Exported: a read the drive answers with z's bytes
def FEDQ(w: Rn.Pw, +z: List<&2, U32>, +h: PWQ(w, z)) -> SPQ(Dv.ask(Rn.want(w), z), z):
  match w:
    case Rn.Pw{c, b, +st, +tot0, +cf, +t16, rq}:
      match b:
        case Rn.Bt{+bspec, +bp, +bp2, xs, +fd, +bspec2, +bp3, t}:
          match rq:
            case Rn.Rq{+spec, +cs, +q3, got, +p, left}:
              FED2Q(left, c, bspec, bp, bp2, xs, fd, bspec2, bp3, t, st, tot0, cf, t16, spec, cs, q3, got, p, z, h)

# The walk
# --------

# Exported: the drive with the batch facts at every read and step
type DQ<-z: List<&2, U32>, -s: Rn.Sp, -out: List<&2, U32>, -e: Dv.End> is Type:
  QRead{-w: Rn.Pw, hs: {s == Rn.SIn{w} : Rn.Sp}, q: PWQ(w, z), d: DQ<z, Dv.ask(Rn.want(w), z), out, e>}
  QStep{xs: List<&1, C.Oc>, -p: Rn.Pz, hs: {s == Rn.SOut{Rn.Nx{xs, p, Rr.RGo{}}} : Rn.Sp}, q: PZQ(p, z),
    o2: List<&2, U32>, d: DQ<z, Rn.next(p), o2, e>, ho: {out == List.append(&2, U32, Dv.oc_bytes(xs), o2) : List<&2, U32>}}
  QLast{xs: List<&1, C.Oc>, -p: Rn.Pz, -st: Rr.Rs, hs: {s == Rn.SOut{Rn.Nx{xs, p, st}} : Rn.Sp}, q: PZQ(p, z), hg: {Dv.going(st) == False{} : Bool}, ho: {out == Dv.oc_bytes(xs) : List<&2, U32>}, he: {e == Dv.Stop{st} : Dv.End}}
  QCut{ho: {out == [] : List<&2, U32>}, he: {e == Dv.Failed{} : Dv.End}}

# Exported: the walk, node by node
def QWALK(+z: List<&2, U32>, -s: Rn.Sp, -out: List<&2, U32>, -e: Dv.End, d: Dv.Drive<z, s, out, e>, +q: SPQ(s, z)) -> DQ<z, s, out, e>:
  match d:
    case Dv.Read{w, +hs, d2}:
      QRead{w, hs, (%hs : SPQ(_, z); q), QWALK(z, Dv.ask(Rn.want(w), z), out, e, d2, FEDQ(w, z, (%hs : SPQ(_, z); q)))}
    case Dv.Step{xs, p, +hs, +o2, d2, +ho}:
      QStep{xs, p, hs, (%hs : SPQ(_, z); q), o2, QWALK(z, Rn.next(p), o2, e, d2, NEXTQ(p, z, (%hs : SPQ(_, z); q))), ho}
    case Dv.Last{xs, p, st, +hs, +hg, +ho, +he}:
      QLast{xs, p, st, hs, (%hs : SPQ(_, z); q), hg, ho, he}
    case Dv.Cut{+ho, +he}:
      QCut{ho, he}

# Exported: from the decoder's start on z (Dv.begin)
def QSTART(+z: List<&2, U32>, +tout: U32, +k: U32, -out: List<&2, U32>, -e: Dv.End, d: Dv.Drive<z, Dv.begin(z, tout, k), out, e>) -> DQ<z, Dv.begin(z, tout, k), out, e>:
  QWALK(z, Dv.begin(z, tout, k), out, e, d, NEXTQ(Rn.start(BL.len(z), tout, k), z, STARTQ(BL.len(z), tout, k, z)))
