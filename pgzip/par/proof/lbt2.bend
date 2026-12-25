# The batches run.bend reads (PAR-PLAN.md 10, step 11, part 2): run.bend's
# steps and where its batches start. A step at a batch's end (NEXTN) keeps
# the starts P, P2, P3 of its batches (Bt's p, p2, p3) or asks the next
# batch's first read (P < S); a read with reads left (FED1) moves its start
# on by cs with no wrap. START: the decoder's start. For a Drive induction
# and par_ends' measure (lbt's mu, then the reads left). NEXT (any step)
# and FED (any read) close them (since run.bend's fuel_of multiplies by
# 65538n on the right, xpb 51: the stock checker no longer compares the
# fuel in unary).
import Base
import ../../../gzip-frame/reader.bend as Rr
import ../../../gzip-frame/proof/gsh.bend as Gh
import ../../../proof-kit/array.bend as Arr
import ../../../proof-kit/nat.bend as Nt
import ../../plan.bend as Pl
import ../../../deflate/window.bend as W
import ../chain.bend as C
import ../run.bend as Rn
import ./lvw4.bend as Lw4
import ./lbt.bend as Lb

# The invariants
# --------------

# Exported: a batch record's starts
def BTP(b: Rn.Bt, +P: Nat, +P2: Nat, +P3: Nat) -> Data:
  match b:
    case Rn.Bt{spec, +p, +p2, xs, fd, spec2, +p3, t}:
      Sigma<&2, &2, {U32.to_nat(p) == P : Nat}, _ => Sigma<&2, &2, {U32.to_nat(p2) == P2 : Nat}, _ => {U32.to_nat(p3) == P3 : Nat}>>

# Exported: a decoder between two steps: the input's size S, its batches'
# starts
def PZP(z: Rn.Pz, +P: Nat, +P2: Nat, +P3: Nat, +S: Nat) -> Data:
  match z:
    case Rn.Pz{c, rest, b, l, +cf, t16}:
      Sigma<&2, &2, {U32.to_nat(Rn.cf_size(cf)) == S : Nat}, _ => BTP(b, P, P2, P3)>

def NXP(n: Rn.Nx, +P: Nat, +P2: Nat, +P3: Nat, +S: Nat) -> Data:
  match n:
    case Rn.Nx{xs, z, st}:
      PZP(z, P, P2, P3, S)

# Exported: a batch's reads under way from P3 (the batch the chain goes
# through starting below S): j read, L left after the one asked, each of cs
# bytes (0 < cs <= C), the next at P3 + j cs
def PWP(w: Rn.Pw, +P: Nat, +P2: Nat, +P3: Nat, +S: Nat, +L: Nat, +C: Nat) -> Data:
  match w:
    case Rn.Pw{c, b, st, tot0, +cf, t16, rq}:
      match rq:
        case Rn.Rq{spec, +cs, +q3, got, +p, left}:
          Sigma<&2, &2, {U32.to_nat(Rn.cf_size(cf)) == S : Nat}, _ => Sigma<&2, &2, BTP(b, P, P2, P3), _ => Sigma<&2, &2, {left == L : Nat}, _ =>
          Sigma<&2, &2, {Nat.is_lt(P, S) == True{} : Bool}, _ => Sigma<&2, &2, {U32.to_nat(q3) == P3 : Nat}, _ =>
          Sigma<&2, &2, Nat, cp => Sigma<&2, &2, {U32.to_nat(cs) == 1n+cp : Nat}, _ => Sigma<&2, &2, {Nat.is_lt(U32.to_nat(cs), 1n+C) == True{} : Bool}, _ =>
          Sigma<&2, &2, Nat, j => Sigma<&2, &2, {U32.to_nat(p) == Nat.add(P3, Nat.mul(j, U32.to_nat(cs))) : Nat}, _ =>
          {Nat.add(j, 1n+L) == Rn.nreg(Rn.cf_size(cf), cs, Rn.cf_k(cf)) : Nat}>>>>>>>>>>

# Exported: run.bend's answer: bytes with the decoder (PZP), or a read
# under way (PWP, some reads left)
def SPP(s: Rn.Sp, +P: Nat, +P2: Nat, +P3: Nat, +S: Nat, +C: Nat) -> Data:
  match s:
    case Rn.SOut{n}:
      NXP(n, P, P2, P3, S)
    case Rn.SIn{w}:
      Sigma<&2, &2, Nat, L => PWP(w, P, P2, P3, S, L, C)>

# Exported: what a read gives: the next read (L = 1 + L2 reads were left),
# or (L = 0) the batch's bytes with the starts moved on by X
def FR(s: Rn.Sp, +P: Nat, +P2: Nat, +P3: Nat, +S: Nat, +L: Nat, +C: Nat) -> Data:
  match s:
    case Rn.SIn{w}:
      Sigma<&2, &2, Nat, L2 => Sigma<&2, &2, {L == 1n+L2 : Nat}, _ => PWP(w, P, P2, P3, S, L2, C)>>
    case Rn.SOut{n}:
      Sigma<&2, &2, Nat, X => Sigma<&2, &2, {L == 0n : Nat}, _ => Sigma<&2, &2, NXP(n, P2, P3, Nat.add(P3, X), S), _ =>
      Sigma<&2, &2, {Nat.is_lt(0n, X) == True{} : Bool}, _ => {Nat.is_lt(X, 1n+Nat.add(S, C)) == True{} : Bool}>>>>

# A step's bytes
# --------------

def MORE(+cf: Rn.Cf, r: C.Cr, -b: Rn.Bt, -l: Rn.Lp, +t16: Nat, +P: Nat, +P2: Nat, +P3: Nat, +S: Nat, +hz: PZP(Rn.Pz{C.start(4n), [], b, l, cf, t16}, P, P2, P3, S)) -> NXP(Rn.more(r, b, l, cf, t16), P, P2, P3, S):
  match r:
    case C.Cr{c, +base, rest, h}:
      match c:
        case C.Ch{rd, +em, out}:
          match rd:
            case Rr.Rd{z, +crc, +cnt, +tot, +from, at, +eof, st}:
              hz

def LAST(+cf: Rn.Cf, c: C.Cb, -b: Rn.Bt, -l: Rn.Lp, +t16: Nat, +P: Nat, +P2: Nat, +P3: Nat, +S: Nat, +hz: PZP(Rn.Pz{C.start(4n), [], b, l, cf, t16}, P, P2, P3, S)) -> NXP(Rn.last(c, b, l, cf, t16), P, P2, P3, S):
  match c:
    case C.Cb{ch, +base}:
      match ch:
        case C.Ch{rd, +em, xs}:
          match rd:
            case Rr.Rd{z, +crc, +cnt, +tot, +from, at, +eof, st}:
              match z:
                case W.Wz{br, out, +pos, ph, last}:
                  hz

# Arithmetic
# ----------

def NOTF(c: Bool, +h: {Bool.not(c) == False{} : Bool}) -> {c == True{} : Bool}:
  match c:
    case True{}:
      {==}
    case False{}:
      Equal.sym(Bool, Bool.not(False{}), False{}, h)

def PRE(n: Nat, +h: {Nat.is_lt(0n, n) == True{} : Bool}) -> {n == 1n+Nat.sub(n, 1n) : Nat}:
  match n:
    case 0n:
      Nt.lt0.no({0n == 1n+Nat.sub(0n, 1n) : Nat}, 0n, h)
    case 1n+(+q):
      Equal.cong(Nat, Nat, x => 1n+x, q, Nat.sub(1n+q, 1n), Equal.sym(Nat, Nat.sub(1n+q, 1n), q, Lb.SUB1(q)))

def AJ(+a: Nat, +m: Nat, +c: Nat) -> {Nat.add(Nat.add(a, m), c) == Nat.add(a, Nat.add(c, m)) : Nat}:
  Equal.trans(Nat, Nat.add(Nat.add(a, m), c), Nat.add(a, Nat.add(m, c)), Nat.add(a, Nat.add(c, m)), Arr.C4.Nat.add_assoc(a, m, c),
    Equal.cong(Nat, Nat, x => Nat.add(a, x), Nat.add(m, c), Nat.add(c, m), Nt.add.comm(m, c)))

def X0(+j: Nat, +CS: Nat, +cp: Nat, +hcp: {CS == 1n+cp : Nat}) -> {Nat.is_lt(0n, Nat.mul(1n+j, CS)) == True{} : Bool}:
  %Equal.sym(Nat, CS, 1n+cp, hcp) : {Nat.is_lt(0n, Nat.mul(1n+j, _)) == True{} : Bool}
  {==}

# j + 1 + L regions of cs bytes from P3: the (j + 1)th ends at most S + C
# past P3
def XB(+size: U32, +cs: U32, +k: U32, +S: Nat, +C: Nat, +j: Nat, +L: Nat, +cp: Nat, +hcp: {U32.to_nat(cs) == 1n+cp : Nat}, +hcC: {Nat.is_lt(U32.to_nat(cs), 1n+C) == True{} : Bool}, +hn: {Nat.add(j, 1n+L) == Rn.nreg(size, cs, k) : Nat}, +hS: {U32.to_nat(size) == S : Nat}) -> {Nat.is_lt(Nat.mul(1n+j, U32.to_nat(cs)), 1n+Nat.add(S, C)) == True{} : Bool}:
  +CS = U32.to_nat(cs)
  +NR = Rn.nreg(size, cs, k)
  +e1 = Equal.trans(Nat, 1n+Nat.add(j, L), Nat.add(j, 1n+L), NR, Equal.sym(Nat, Nat.add(j, 1n+L), 1n+Nat.add(j, L), Arr.C4.Nat.add_succ(j, L)), hn)
  +h1 = Nt.le.rwb(1n+j, 1n+Nat.add(j, L), NR, e1, Nt.le.addr(j, L))
  +h2 = Lb.ML(1n+j, NR, CS, h1)
  +h3 = Lb.NR.c(size, cs, k, cp, hcp)
  +h4 = Nt.le.rw(Nat.add(U32.to_nat(size), CS), Nat.add(S, CS), Nat.add(S, C), Equal.cong(Nat, Nat, x => Nat.add(x, CS), U32.to_nat(size), S, hS), Nt.add.le.r(S, CS, C, hcC))
  Nt.le.trans(Nat.mul(1n+j, CS), Nat.mul(NR, CS), Nat.add(S, C), h2, Nt.le.trans(Nat.mul(NR, CS), Nat.add(U32.to_nat(size), CS), Nat.add(S, C), h3, h4))

# and does not wrap: the next read's start
def NW(+p: U32, +size: U32, +cs: U32, +k: U32, +P: Nat, +P2: Nat, +P3: Nat, +S: Nat, +C: Nat, +j: Nat, +L: Nat, +cp: Nat, +e32: Nat, +h32e: {e32 == 32n : Nat},
    +hcp: {U32.to_nat(cs) == 1n+cp : Nat}, +hcC: {Nat.is_lt(U32.to_nat(cs), 1n+C) == True{} : Bool}, +hn: {Nat.add(j, 1n+L) == Rn.nreg(size, cs, k) : Nat}, +hS: {U32.to_nat(size) == S : Nat},
    +hpj: {U32.to_nat(p) == Nat.add(P3, Nat.mul(j, U32.to_nat(cs))) : Nat}, +pb: Lb.PB<P, P2, P3, S, C>, +hP: {Nat.is_lt(P, S) == True{} : Bool},
    +hW: {Nat.is_lt(Nat.add(S, Nat.add(Nat.add(S, C), Nat.add(Nat.add(S, C), Nat.add(S, C)))), 1n+Arr.C4.Nat.up(e32, 1n)) == True{} : Bool})
    -> {U32.to_nat((p + cs : U32)) == Nat.add(P3, Nat.mul(1n+j, U32.to_nat(cs))) : Nat}:
  +CS = U32.to_nat(cs)
  +Y = Nat.add(S, C)
  +T = Nat.add(P3, Nat.mul(1n+j, CS))
  +e1 = Equal.trans(Nat, Nat.add(U32.to_nat(p), CS), Nat.add(Nat.add(P3, Nat.mul(j, CS)), CS), T, Equal.cong(Nat, Nat, x => Nat.add(x, CS), U32.to_nat(p), Nat.add(P3, Nat.mul(j, CS)), hpj), AJ(P3, Nat.mul(j, CS), CS))
  +b1 = Nt.add.le.r(P3, Nat.mul(1n+j, CS), Y, XB(size, cs, k, S, C, j, L, cp, hcp, hcC, hn, hS))
  +b2 = Lb.PBB(P, P2, P3, S, C, pb, hP)
  +b3 = Nt.lt.le(Nat.add(S, Nat.add(Y, Nat.add(Y, Y))), T, Arr.C4.Nat.up(e32, 1n), Nt.le.lt(T, Nat.add(P3, Y), Nat.add(S, Nat.add(Y, Nat.add(Y, Y))), b1, b2), hW)
  +b4 = Nt.lt.rw(Nat.add(U32.to_nat(p), CS), T, Arr.C4.Nat.up(e32, 1n), e1, b3)
  Equal.trans(Nat, U32.to_nat((p + cs : U32)), Nat.add(U32.to_nat(p), CS), T, Gh.UA(p, cs, U32.to_nat(p), CS, {==}, {==}, (%h32e : {Nat.is_lt(Nat.add(U32.to_nat(p), CS), Arr.C4.Nat.up(_, 1n)) == True{} : Bool}; b4)), e1)

# (a + b) c = a c + b c
def MAD(a: Nat, +b: Nat, +c: Nat) -> {Nat.mul(Nat.add(a, b), c) == Nat.add(Nat.mul(a, c), Nat.mul(b, c)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+(+q):
      Equal.trans(Nat, Nat.add(c, Nat.mul(Nat.add(q, b), c)), Nat.add(c, Nat.add(Nat.mul(q, c), Nat.mul(b, c))), Nat.add(Nat.add(c, Nat.mul(q, c)), Nat.mul(b, c)),
        Equal.cong(Nat, Nat, x => Nat.add(c, x), Nat.mul(Nat.add(q, b), c), Nat.add(Nat.mul(q, c), Nat.mul(b, c)), MAD(q, b, c)),
        Equal.sym(Nat, Nat.add(Nat.add(c, Nat.mul(q, c)), Nat.mul(b, c)), Nat.add(c, Nat.add(Nat.mul(q, c), Nat.mul(b, c))), Arr.C4.Nat.add_assoc(c, Nat.mul(q, c), Nat.mul(b, c))))

# Exported: the views after the one read at p = P3 + j cs, L of them, start
# below 2^32: p + L cs < P3 + nreg cs <= P3 + S + C (lvw2's VCB, lvw5's
# BVC: hw; views past the input need it, their starts are not bounded by
# the input's size)
def HWB(+p: U32, +size: U32, +cs: U32, +k: U32, +P: Nat, +P2: Nat, +P3: Nat, +S: Nat, +C: Nat, +j: Nat, +L: Nat, +cp: Nat, +e32: Nat,
    +hcp: {U32.to_nat(cs) == 1n+cp : Nat}, +hcC: {Nat.is_lt(U32.to_nat(cs), 1n+C) == True{} : Bool}, +hn: {Nat.add(j, 1n+L) == Rn.nreg(size, cs, k) : Nat}, +hS: {U32.to_nat(size) == S : Nat},
    +hpj: {U32.to_nat(p) == Nat.add(P3, Nat.mul(j, U32.to_nat(cs))) : Nat}, +pb: Lb.PB<P, P2, P3, S, C>, +hP: {Nat.is_lt(P, S) == True{} : Bool},
    +hW: {Nat.is_lt(Nat.add(S, Nat.add(Nat.add(S, C), Nat.add(Nat.add(S, C), Nat.add(S, C)))), 1n+Arr.C4.Nat.up(e32, 1n)) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(U32.to_nat(p), Nat.mul(L, U32.to_nat(cs))), Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}:
  +CS = U32.to_nat(cs)
  +Y = Nat.add(S, C)
  +JC = Nat.mul(j, CS)
  +LC = Nat.mul(L, CS)
  +NR = Rn.nreg(size, cs, k)
  +U = Arr.C4.Nat.up(e32, 1n)
  +Z = Nat.add(S, Nat.add(Y, Nat.add(Y, Y)))
  +e1 = Equal.trans(Nat, Nat.add(U32.to_nat(p), LC), Nat.add(Nat.add(P3, JC), LC), Nat.add(P3, Nat.add(JC, LC)), Equal.cong(Nat, Nat, x => Nat.add(x, LC), U32.to_nat(p), Nat.add(P3, JC), hpj), Arr.C4.Nat.add_assoc(P3, JC, LC))
  +e2 = Equal.trans(Nat, Nat.mul(NR, CS), Nat.mul(Nat.add(j, 1n+L), CS), Nat.add(JC, Nat.add(CS, LC)), Equal.cong(Nat, Nat, x => Nat.mul(x, CS), NR, Nat.add(j, 1n+L), Equal.sym(Nat, Nat.add(j, 1n+L), NR, hn)), MAD(j, 1n+L, CS))
  +b0 = Nt.lt.sub2(LC, Nat.add(CS, LC), 1n+Nat.add(cp, LC), Equal.cong(Nat, Nat, x => Nat.add(x, LC), CS, 1n+cp, hcp), Nt.le.addl(cp, LC))
  +b1 = Nt.lt.addl(JC, LC, Nat.add(CS, LC), b0)
  +h4 = Nt.le.rw(Nat.add(U32.to_nat(size), CS), Nat.add(S, CS), Y, Equal.cong(Nat, Nat, x => Nat.add(x, CS), U32.to_nat(size), S, hS), Nt.add.le.r(S, CS, C, hcC))
  +h5 = Nt.le.trans(Nat.mul(NR, CS), Nat.add(U32.to_nat(size), CS), Y, Lb.NR.c(size, cs, k, cp, hcp), h4)
  +b2 = Nt.le.rw(Nat.add(JC, Nat.add(CS, LC)), Nat.mul(NR, CS), Y, Equal.sym(Nat, Nat.mul(NR, CS), Nat.add(JC, Nat.add(CS, LC)), e2), h5)
  +b3 = Nt.lt.le(Nat.add(JC, Nat.add(CS, LC)), Nat.add(JC, LC), Y, b1, b2)
  +b4 = Nt.lt.addl(P3, Nat.add(JC, LC), Y, b3)
  +b5 = Nt.lt.le(Nat.add(P3, Y), Nat.add(P3, Nat.add(JC, LC)), Z, b4, Nt.lt.le1(Nat.add(P3, Y), Z, Lb.PBB(P, P2, P3, S, C, pb, hP)))
  Nt.lt.rw(Nat.add(U32.to_nat(p), LC), Nat.add(P3, Nat.add(JC, LC)), U, e1, Nt.lt.le(Z, Nat.add(P3, Nat.add(JC, LC)), U, b5, hW))

# The batch's bytes after its last read
# -------------------------------------

def NXT(+cf: Rn.Cf, r1: C.Cb & U32, n: List<&1, C.Sx> & Pl.Found, -rest: List<&1, C.Sx>, +t16: Nat, +st: Pl.PSt, +spec: Bool, +p: U32, +p2: U32, +tot0: U32, +spec2: Bool, +p3: U32, +spec3: Bool, +p4: U32, -t3: C.Rt,
    +P2: Nat, +P3: Nat, +P4: Nat, +S: Nat, +hS: {U32.to_nat(Rn.cf_size(cf)) == S : Nat}, +h2: {U32.to_nat(p2) == P2 : Nat}, +h3: {U32.to_nat(p3) == P3 : Nat}, +h4: {U32.to_nat(p4) == P4 : Nat})
    -> NXP(Rn.nx_tot(r1, n, rest, cf, t16, st, spec, p, p2, tot0, spec2, p3, spec3, p4, t3), P2, P3, P4, S):
  match cf:
    case Rn.Cf{+size, +look, +k}:
      match r1:
        case (cb, +tot):
          match cb:
            case C.Cb{ch, +base}:
              match ch:
                case C.Ch{rd, +em, out}:
                  match n:
                    case (xs, +fd):
                      (hS, (h2, (h3, h4)))

def NXB(+cf: Rn.Cf, r: C.Cr & C.St, +t16: Nat, +st: Pl.PSt, +spec: Bool, +p: U32, +p2: U32, +tot0: U32, +spec2: Bool, +p3: U32, +spec3: Bool, +p4: U32, -t3: C.Rt,
    +P2: Nat, +P3: Nat, +P4: Nat, +S: Nat, +hS: {U32.to_nat(Rn.cf_size(cf)) == S : Nat}, +h2: {U32.to_nat(p2) == P2 : Nat}, +h3: {U32.to_nat(p3) == P3 : Nat}, +h4: {U32.to_nat(p4) == P4 : Nat})
    -> NXP(Rn.nx_both(r, cf, t16, st, spec, p, p2, tot0, spec2, p3, spec3, p4, t3), P2, P3, P4, S):
  match r:
    case (cr, t):
      match cr:
        case C.Cr{c, +base, rest, h}:
          NXT(cf, Rn.total(C.Cb{c, base}), Rn.found(C.st_list(t, []), 0n, 0n, []), rest, t16, st, spec, p, p2, tot0, spec2, p3, spec3, p4, t3, P2, P3, P4, S, hS, h2, h3, h4)

# A step
# ------

# the first read asked (n = 1 + L reads)
def ASKD(n: Nat, -c: C.Cb, -b: Rn.Bt, +st: Pl.PSt, +tot0: U32, +cf: Rn.Cf, +t16: Nat, +spec: Bool, +cs: U32, +p3: U32,
    +P: Nat, +P2: Nat, +P3: Nat, +S: Nat, +C: Nat, +L: Nat, +e: {n == 1n+L : Nat}, +hS: {U32.to_nat(Rn.cf_size(cf)) == S : Nat}, +hb: BTP(b, P, P2, P3), +hP: {Nat.is_lt(P, S) == True{} : Bool},
    +hq3: {U32.to_nat(p3) == P3 : Nat}, +cp: Nat, +hcp: {U32.to_nat(cs) == 1n+cp : Nat}, +hcC: {Nat.is_lt(U32.to_nat(cs), 1n+C) == True{} : Bool},
    +hpj: {U32.to_nat(p3) == Nat.add(P3, Nat.mul(0n, U32.to_nat(cs))) : Nat}, +hn: {Nat.add(0n, 1n+L) == Rn.nreg(Rn.cf_size(cf), cs, Rn.cf_k(cf)) : Nat})
    -> SPP(Rn.asked(n, c, b, st, tot0, cf, t16, spec, cs, p3, [], p3), P, P2, P3, S, C):
  match n:
    case 0n:
      Nt.lt0.no(SPP(Rn.asked(0n, c, b, st, tot0, cf, t16, spec, cs, p3, [], p3), P, P2, P3, S, C), L, (%Equal.sym(Nat, 0n, 1n+L, e) : {Nat.is_lt(L, _) == True{} : Bool}; Nt.lt.self(L)))
    case 1n+(+l):
      +hl = Equal.cong(Nat, Nat, x => Nt.prd(x), 1n+l, 1n+L, e)
      (l, (hS, (hb, ({==}, (hP, (hq3, (cp, (hcp, (hcC, (0n, (hpj, Equal.trans(Nat, Nat.add(0n, 1n+l), Nat.add(0n, 1n+L), Rn.nreg(Rn.cf_size(cf), cs, Rn.cf_k(cf)), Equal.cong(Nat, Nat, x => 1n+x, l, L, hl), hn))))))))))))

def GO2(+cs: U32, +cr: Lw4.CR<cs>, -c: C.Cb, -b: Rn.Bt, +p3: U32, +st: Pl.PSt, +tot0: U32, +cf: Rn.Cf, +t16: Nat, +s3: Bool,
    +P: Nat, +P2: Nat, +P3: Nat, +S: Nat, +C: Nat, +hC: {C == U32.to_nat(524288) : Nat}, +hS: {U32.to_nat(Rn.cf_size(cf)) == S : Nat}, +hb: BTP(b, P, P2, P3), +hq3: {U32.to_nat(p3) == P3 : Nat}, +hP: {Nat.is_lt(P, S) == True{} : Bool})
    -> SPP(Rn.asked(Rn.nreg(Rn.cf_size(cf), cs, Rn.cf_k(cf)), c, b, st, tot0, cf, t16, s3, cs, p3, [], p3), P, P2, P3, S, C):
  match cr:
    case Lw4.CR{+f0, +f1, +f2, +f3, +f4, +f5, +f6}:
      +CS = U32.to_nat(cs)
      +NR = Rn.nreg(Rn.cf_size(cf), cs, Rn.cf_k(cf))
      +hcp = PRE(CS, Nt.u.lt(0, cs, f0))
      +hcC = Nt.nlt.le(CS, C, (%Equal.sym(Nat, C, U32.to_nat(524288), hC) : {Nat.is_lt(_, CS) == False{} : Bool}; Nt.u.nlt(524288, cs, f1)))
      +e = PRE(NR, Lb.NR.lo(Rn.cf_size(cf), cs, Rn.cf_k(cf)))
      ASKD(NR, c, b, st, tot0, cf, t16, s3, cs, p3, P, P2, P3, S, C, Nat.sub(NR, 1n), e, hS, hb, hP, hq3, Nat.sub(CS, 1n), hcp, hcC,
        Equal.trans(Nat, U32.to_nat(p3), P3, Nat.add(P3, 0n), hq3, Equal.sym(Nat, Nat.add(P3, 0n), P3, Arr.C4.Nat.add_zero(P3))), Equal.sym(Nat, NR, 1n+Nat.sub(NR, 1n), e))

def GO(+cf: Rn.Cf, b: Rn.Bt, s: Pl.Step, -c: C.Cb, +t16: Nat, +tot0: U32, +P: Nat, +P2: Nat, +P3: Nat, +S: Nat, +C: Nat, +hC: {C == U32.to_nat(524288) : Nat},
    +hS: {U32.to_nat(Rn.cf_size(cf)) == S : Nat}, +hb: BTP(b, P, P2, P3), +hP: {Nat.is_lt(P, S) == True{} : Bool}) -> SPP(Rn.go(b, s, c, cf, t16, tot0), P, P2, P3, S, C):
  match b:
    case Rn.Bt{+spec, +p, +p2, xs, +fd, +spec2, +p3, t}:
      match s:
        case Pl.Step{+bt, +st}:
          match hb:
            case (+h1, +hr):
              match hr:
                case (+h2, +h3):
                  GO2(Rn.cs_of(t16, bt), Lw4.CSB(t16, bt), c, Rn.Bt{spec, p, p2, xs, fd, spec2, p3, t}, p3, st, tot0, cf, t16, Pl.Batch.spec(bt) && U32.is_lt(p3, Rn.cf_size(cf)),
                    P, P2, P3, S, C, hC, hS, (h1, (h2, h3)), h3, hP)

# the batch's end, or its next batch
def TURN(e: Bool, +cf: Rn.Cf, c: C.Cb, +spec: Bool, +p: U32, +p2: U32, xs: List<&1, C.Sx>, +fd: Pl.Found, +spec2: Bool, +p3: U32, t: C.Rt, l: Rn.Lp, +t16: Nat,
    +P: Nat, +P2: Nat, +P3: Nat, +S: Nat, +C: Nat, +hC: {C == U32.to_nat(524288) : Nat}, +he: {U32.is_le(Rn.cf_size(cf), p) == e : Bool}, +hS: {U32.to_nat(Rn.cf_size(cf)) == S : Nat}, +hb: BTP(Rn.Bt{spec, p, p2, xs, fd, spec2, p3, t}, P, P2, P3))
    -> SPP(Rn.turn(e, c, Rn.Bt{spec, p, p2, xs, fd, spec2, p3, t}, l, cf, t16), P, P2, P3, S, C):
  match e:
    case True{}:
      LAST(cf, c, Rn.Bt{spec, p, p2, xs, fd, spec2, p3, t}, l, t16, P, P2, P3, S, (hS, hb))
    case False{}:
      match l:
        case Rn.Lp{+st, +sn, +tot}:
          match hb:
            case (+h1, +hr):
              +size = Rn.cf_size(cf)
              +e1 = Equal.trans(Bool, Bool.not(Nat.is_lt(U32.to_nat(p), U32.to_nat(size))), U32.is_le(size, p), False{}, Equal.sym(Bool, U32.is_le(size, p), Bool.not(Nat.is_lt(U32.to_nat(p), U32.to_nat(size))), Arr.BP.U.le(size, p)), he)
              +e2 = NOTF(Nat.is_lt(U32.to_nat(p), U32.to_nat(size)), e1)
              GO(cf, Rn.Bt{spec, p, p2, xs, fd, spec2, p3, t}, Pl.plan(t16, st, sn, fd), c, t16, tot, P, P2, P3, S, C, hC, hS, (h1, hr),
                (%hS : {Nat.is_lt(P, _) == True{} : Bool}; (%h1 : {Nat.is_lt(_, U32.to_nat(size)) == True{} : Bool}; e2)))

# Exported: a step from a decoder between two steps (PZP) at its batch's
# end: bytes with the same batches' starts (the input's end), or (P < S) the
# first read of the next batch
def NEXTN(c: C.Cb, b: Rn.Bt, l: Rn.Lp, +cf: Rn.Cf, +t16: Nat, +P: Nat, +P2: Nat, +P3: Nat, +S: Nat, +C: Nat, +hC: {C == U32.to_nat(524288) : Nat}, +hz: PZP(Rn.Pz{c, [], b, l, cf, t16}, P, P2, P3, S))
    -> SPP(Rn.next(Rn.Pz{c, [], b, l, cf, t16}), P, P2, P3, S, C):
  match b:
    case Rn.Bt{+spec, +p, +p2, xs, +fd, +spec2, +p3, t}:
      match hz:
        case (+hS, +hb):
          TURN(U32.is_le(Rn.cf_size(cf), p), cf, c, spec, p, p2, xs, fd, spec2, p3, t, l, t16, P, P2, P3, S, C, hC, {==}, hS, hb)

# Exported: the decoder at its start
def START(+m: U32, +tout: U32, +k: U32) -> PZP(Rn.start(m, tout, k), 0n, 0n, 0n, U32.to_nat(m)):
  ({==}, ({==}, ({==}, {==})))

# A read
# ------

# Exported: a read done with reads left (L = 1 + l2, the read asked by
# fed's asked): the next read, from P3 + (j + 1) cs, no wrap (the input below
# 2^32 by 4 S + 3 C)
def FED1(+l2: Nat, c: C.Cb, +bspec: Bool, +bp: U32, +bp2: U32, xs: List<&1, C.Sx>, +fd: Pl.Found, +bspec2: Bool, +bp3: U32, t: C.Rt, +st: Pl.PSt, +tot0: U32, +cf: Rn.Cf, +t16: Nat,
    +spec: Bool, +cs: U32, +q3: U32, -got: List<&1, C.Rg>, -g2: List<&1, C.Rg>, +p: U32, +P: Nat, +P2: Nat, +P3: Nat, +S: Nat, +L: Nat, +C: Nat, +e32: Nat, +h32e: {e32 == 32n : Nat}, +pb: Lb.PB<P, P2, P3, S, C>,
    +hW: {Nat.is_lt(Nat.add(S, Nat.add(Nat.add(S, C), Nat.add(Nat.add(S, C), Nat.add(S, C)))), 1n+Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    +h: PWP(Rn.Pw{c, Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, st, tot0, cf, t16, Rn.Rq{spec, cs, q3, got, p, 1n+l2}}, P, P2, P3, S, L, C))
    -> FR(Rn.asked(1n+l2, c, Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, st, tot0, cf, t16, spec, cs, q3, g2, (p + cs : U32)), P, P2, P3, S, L, C):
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
                        case (+hP, +r4):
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
                                                  +size = Rn.cf_size(cf)
                                                  +k = Rn.cf_k(cf)
                                                  +h4 = NW(p, size, cs, k, P, P2, P3, S, C, j, L, cp, e32, h32e, hcp, hcC, hn, hS, hpj, pb, hP, hW)
                                                  +NR = Rn.nreg(size, cs, k)
                                                  +hn2 = Equal.trans(Nat, 1n+Nat.add(j, 1n+l2), Nat.add(j, 1n+(1n+l2)), NR, Equal.sym(Nat, Nat.add(j, 1n+(1n+l2)), 1n+Nat.add(j, 1n+l2), Arr.C4.Nat.add_succ(j, 1n+l2)),
                                                    Equal.trans(Nat, Nat.add(j, 1n+(1n+l2)), Nat.add(j, 1n+L), NR, Equal.cong(Nat, Nat, x => Nat.add(j, 1n+x), 1n+l2, L, hL), hn))
                                                  (l2, (Equal.sym(Nat, 1n+l2, L, hL), (hS, ((h1, (h2, h3)), ({==}, (hP, (hq3, (cp, (hcp, (hcC, (1n+j, (h4, hn2))))))))))))

# Steps and reads, all cases
# --------------------------

# Exported: a step from a decoder between two steps (PZP): bytes with the
# same batches' starts, or (P < S) the first read of the next batch
def NEXT(z: Rn.Pz, +P: Nat, +P2: Nat, +P3: Nat, +S: Nat, +C: Nat, +hC: {C == U32.to_nat(524288) : Nat}, +hz: PZP(z, P, P2, P3, S)) -> SPP(Rn.next(z), P, P2, P3, S, C):
  match z:
    case Rn.Pz{c, rest, b, l, +cf, +t16}:
      match rest:
        case Con{x, t}:
          MORE(cf, Rn.run(Con{x, t}, c, Rn.fuel_of(cf)), b, l, t16, P, P2, P3, S, hz)
        case Nil{}:
          match b:
            case Rn.Bt{+spec, +p, +p2, xs, +fd, +spec2, +p3, t}:
              match hz:
                case (+hS, +hb):
                  TURN(U32.is_le(Rn.cf_size(cf), p), cf, c, spec, p, p2, xs, fd, spec2, p3, t, l, t16, P, P2, P3, S, C, hC, {==}, hS, hb)


# A read done: none left (0n), or more
def FED0(c: C.Cb, +bspec: Bool, +bp: U32, +bp2: U32, xs: List<&1, C.Sx>, +fd: Pl.Found, +bspec2: Bool, +bp3: U32, t: C.Rt, +st: Pl.PSt, +tot0: U32, +cf: Rn.Cf, +t16: Nat,
    +spec: Bool, +cs: U32, +q3: U32, -got: List<&1, C.Rg>, -g2: List<&1, C.Rg>, +p: U32, +P: Nat, +P2: Nat, +P3: Nat, +S: Nat, +L: Nat, +C: Nat, +e32: Nat, +h32e: {e32 == 32n : Nat}, +pb: Lb.PB<P, P2, P3, S, C>,
    +hW: {Nat.is_lt(Nat.add(S, Nat.add(Nat.add(S, C), Nat.add(Nat.add(S, C), Nat.add(S, C)))), 1n+Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    +h: PWP(Rn.Pw{c, Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, st, tot0, cf, t16, Rn.Rq{spec, cs, q3, got, p, 0n}}, P, P2, P3, S, L, C))
    -> FR(Rn.asked(0n, c, Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, st, tot0, cf, t16, spec, cs, q3, g2, (p + cs : U32)), P, P2, P3, S, L, C):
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
                        case (+hP, +r4):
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
                                                  +size = Rn.cf_size(cf)
                                                  +k = Rn.cf_k(cf)
                                                  +h4 = NW(p, size, cs, k, P, P2, P3, S, C, j, L, cp, e32, h32e, hcp, hcC, hn, hS, hpj, pb, hP, hW)
                                                  +X = Nat.mul(1n+j, U32.to_nat(cs))
                                                  +nx = NXB(cf, Rn.both(xs, c, Rn.fuel_of(cf), t), t16, st, bspec, bp, bp2, tot0, bspec2, bp3, spec, (p + cs : U32), Rn.rt_tree(32n, Rn.rt_leaves(g2, [])), P2, P3, Nat.add(P3, X), S, hS, h2, h3, h4)
                                                  (X, (Equal.sym(Nat, 0n, L, hL), (nx, (X0(j, U32.to_nat(cs), cp, hcp), XB(size, cs, k, S, C, j, L, cp, hcp, hcC, hn, hS)))))


def FED2(left: Nat, c: C.Cb, +bspec: Bool, +bp: U32, +bp2: U32, xs: List<&1, C.Sx>, +fd: Pl.Found, +bspec2: Bool, +bp3: U32, t: C.Rt, +st: Pl.PSt, +tot0: U32, +cf: Rn.Cf, +t16: Nat,
    +spec: Bool, +cs: U32, +q3: U32, -got: List<&1, C.Rg>, -g2: List<&1, C.Rg>, +p: U32, +P: Nat, +P2: Nat, +P3: Nat, +S: Nat, +L: Nat, +C: Nat, +e32: Nat, +h32e: {e32 == 32n : Nat}, +pb: Lb.PB<P, P2, P3, S, C>,
    +hW: {Nat.is_lt(Nat.add(S, Nat.add(Nat.add(S, C), Nat.add(Nat.add(S, C), Nat.add(S, C)))), 1n+Arr.C4.Nat.up(e32, 1n)) == True{} : Bool},
    +h: PWP(Rn.Pw{c, Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, st, tot0, cf, t16, Rn.Rq{spec, cs, q3, got, p, left}}, P, P2, P3, S, L, C))
    -> FR(Rn.asked(left, c, Rn.Bt{bspec, bp, bp2, xs, fd, bspec2, bp3, t}, st, tot0, cf, t16, spec, cs, q3, g2, (p + cs : U32)), P, P2, P3, S, L, C):
  match left:
    case 0n:
      FED0(c, bspec, bp, bp2, xs, fd, bspec2, bp3, t, st, tot0, cf, t16, spec, cs, q3, got, g2, p, P, P2, P3, S, L, C, e32, h32e, pb, hW, h)
    case 1n+(+l2):
      FED1(l2, c, bspec, bp, bp2, xs, fd, bspec2, bp3, t, st, tot0, cf, t16, spec, cs, q3, got, g2, p, P, P2, P3, S, L, C, e32, h32e, pb, hW, h)


# Exported: a read done (the input below 2^32 by 4 S + 3 C)
def FED(w: Rn.Pw, a: Array<U32>, +P: Nat, +P2: Nat, +P3: Nat, +S: Nat, +L: Nat, +C: Nat, +e32: Nat, +h32e: {e32 == 32n : Nat}, +pb: Lb.PB<P, P2, P3, S, C>,
    +hW: {Nat.is_lt(Nat.add(S, Nat.add(Nat.add(S, C), Nat.add(Nat.add(S, C), Nat.add(S, C)))), 1n+Arr.C4.Nat.up(e32, 1n)) == True{} : Bool}, +h: PWP(w, P, P2, P3, S, L, C))
    -> FR(Rn.fed(w, a), P, P2, P3, S, L, C):
  match w:
    case Rn.Pw{c, b, +st, +tot0, +cf, +t16, rq}:
      match b:
        case Rn.Bt{+bspec, +bp, +bp2, xs, +fd, +bspec2, +bp3, t}:
          match rq:
            case Rn.Rq{+spec, +cs, +q3, got, +p, left}:
              +size = Rn.cf_size(cf)
              +k = Rn.cf_k(cf)
              +NR = Rn.nreg(size, cs, k)
              FED2(left, c, bspec, bp, bp2, xs, fd, bspec2, bp3, t, st, tot0, cf, t16, spec, cs, q3, got, Con{Rn.region(spec, size, cs, p, Rn.vw_n(size, Rn.cf_look(cf), cs, p), a), got}, p, P, P2, P3, S, L, C, e32, h32e, pb, hW, h)
