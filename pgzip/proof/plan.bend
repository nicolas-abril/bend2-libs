# The planner's bounds (plan.bend, LAWS.bend plan_*): chunk sizes between
# 64 KiB and 1 MiB, batches that tile the input and always move, SPEC only
# when no rule fires, the backoff's bounds, views that do not depend on
# when the input arrives, and the planner's fold reaching the input's end
# within its fuel (lemma E for the batch loop).
import Base
import ../plan.bend as P
import ../specm.bend as M
import ./lst.bend as Ls
import ../../proof-kit/array.bend as Arr

# Nats
# ----

# not a < b: b <= a
def nlt.le(+a: Nat, +b: Nat, h: {Nat.is_lt(a, b) == False{} : Bool}) -> {Nat.is_le(b, a) == True{} : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+(+q):
      Arr.C1.Bool.clash.tf({Nat.is_le(1n+q, 0n) == True{} : Bool}, h)
    case 1n+(+p) 0n:
      {==}
    case 1n+(+p) 1n+(+q):
      nlt.le(p, q, h)

# a < b: 1 + a <= b
def lt.le(+a: Nat, +b: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_le(1n+a, b) == True{} : Bool}:
  match a b:
    case a 0n:
      Arr.C1.Bool.clash.ft({Nat.is_le(1n+a, 0n) == True{} : Bool}, h)
    case 0n 1n+(+q):
      Ls.le0(q)
    case 1n+(+p) 1n+(+q):
      lt.le(p, q, h)

# x <= y: c + x <= c + y
def le.addl(+c: Nat, +x: Nat, +y: Nat, h: {Nat.is_le(x, y) == True{} : Bool}) -> {Nat.is_le(Nat.add(c, x), Nat.add(c, y)) == True{} : Bool}:
  match c:
    case 0n:
      h
    case 1n+(+p):
      le.addl(p, x, y, h)

def dbl.pos(+v: Nat, h: {Nat.is_le(1n, v) == True{} : Bool}) -> {Nat.is_le(1n, Nat.double(v)) == True{} : Bool}:
  match v:
    case 0n:
      h
    case 1n+(+q):
      {==}

# 1 <= v: 1 <= v 2^k
def up.pos(k: Nat, +v: Nat, h: {Nat.is_le(1n, v) == True{} : Bool}) -> {Nat.is_le(1n, P.up(k, v)) == True{} : Bool}:
  match k:
    case 0n:
      h
    case 1n+(+p):
      up.pos(p, Nat.double(v), dbl.pos(v, h))

# a <= b: Nat.min(a, b) = a
def min.le(+a: Nat, +b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.min(a, b) == a : Nat}:
  match a b:
    case 0n b:
      {==}
    case 1n+(+p) 0n:
      Arr.C1.Bool.clash.ft({Nat.min(1n+p, 0n) == 1n+p : Nat}, h)
    case 1n+(+p) 1n+(+q):
      Equal.cong(Nat, Nat, z => 1n+z, Nat.min(p, q), p, min.le(p, q, h))

def eq.true(+a: Nat, +b: Nat, h: {Nat.is_eq(a, b) == True{} : Bool}) -> {a == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+(+y):
      Arr.C1.Bool.clash.ft({0n == 1n+y : Nat}, h)
    case 1n+(+x) 0n:
      Arr.C1.Bool.clash.ft({1n+x == 0n : Nat}, h)
    case 1n+(+x) 1n+(+y):
      Equal.cong(Nat, Nat, z => 1n+z, x, y, eq.true(x, y, h))

def and.f(+x: Bool) -> {Bool.and(x, False{}) == False{} : Bool}:
  match x:
    case True{}:
      {==}
    case False{}:
      {==}

# not x: x is False
def not.t(+x: Bool, h: {Bool.not(x) == True{} : Bool}) -> {x == False{} : Bool}:
  match x:
    case True{}:
      Arr.C1.Bool.clash.ft({True{} == False{} : Bool}, h)
    case False{}:
      {==}

def bool.rw(-x: Bool, -y: Bool, e: {x == y : Bool}, h: {x == True{} : Bool}) -> {y == True{} : Bool}:
  Equal.trans(Bool, y, x, True{}, Equal.sym(Bool, x, y, e), h)

# Chunk size
# ----------

def clamp.lo.ge(+x: Nat, +lo: Nat, c: Bool, e: {Nat.is_lt(x, lo) == c : Bool}) -> {Nat.is_le(lo, P.clamp.lo(x, lo, c)) == True{} : Bool}:
  match c:
    case True{}:
      Ls.le.refl(lo)
    case False{}:
      nlt.le(x, lo, e)

def clamp.hi.le(+y: Nat, +hi: Nat, c: Bool, e: {Nat.is_lt(hi, y) == c : Bool}) -> {Nat.is_le(P.clamp.hi(y, hi, c), hi) == True{} : Bool}:
  match c:
    case True{}:
      Ls.le.refl(hi)
    case False{}:
      nlt.le(hi, y, e)

def clamp.hi.ge(+lo: Nat, +y: Nat, +hi: Nat, c: Bool, hy: {Nat.is_le(lo, y) == True{} : Bool}, hh: {Nat.is_le(lo, hi) == True{} : Bool}) -> {Nat.is_le(lo, P.clamp.hi(y, hi, c)) == True{} : Bool}:
  match c:
    case True{}:
      hh
    case False{}:
      hy

def clamp.ge(+x: Nat, +lo: Nat, +hi: Nat, hh: {Nat.is_le(lo, hi) == True{} : Bool}) -> {Nat.is_le(lo, P.clamp(x, lo, hi)) == True{} : Bool}:
  +y = P.clamp.lo(x, lo, Nat.is_lt(x, lo))
  clamp.hi.ge(lo, y, hi, Nat.is_lt(hi, y), clamp.lo.ge(x, lo, Nat.is_lt(x, lo), {==}), hh)

def clamp.le(+x: Nat, +lo: Nat, +hi: Nat) -> {Nat.is_le(P.clamp(x, lo, hi), hi) == True{} : Bool}:
  +y = P.clamp.lo(x, lo, Nat.is_lt(x, lo))
  clamp.hi.le(y, hi, Nat.is_lt(hi, y), {==})

def units.ge(+t: Nat, +r: Nat) -> {Nat.is_le(1n, P.units(t, r)) == True{} : Bool}:
  clamp.ge(Nat.div(Nat.div(t, r), 65536n), 1n, 16n, {==})

def units.le(+t: Nat, +r: Nat) -> {Nat.is_le(P.units(t, r), 16n) == True{} : Bool}:
  clamp.le(Nat.div(Nat.div(t, r), 65536n), 1n, 16n)

# Backoff
# -------

def kinc.le.if(+k: Nat, c: Bool, e: {Nat.is_lt(k, 6n) == c : Bool}) -> {Nat.is_le(P.kinc.if(k, c), 6n) == True{} : Bool}:
  match c:
    case True{}:
      lt.le(k, 6n, e)
    case False{}:
      {==}

def kinc.le(+k: Nat) -> {Nat.is_le(P.kinc(k), 6n) == True{} : Bool}:
  kinc.le.if(k, Nat.is_lt(k, 6n), {==})

# j <= 6: 2^j <= 64
def p2.le(j: Nat, h: {Nat.is_le(j, 6n) == True{} : Bool}) -> {Nat.is_le(P.up(j, 1n), 64n) == True{} : Bool}:
  match j:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
    case 5n:
      {==}
    case 6n:
      {==}
    case 7n+(+q):
      Arr.C1.Bool.clash.ft({Nat.is_le(P.up(7n+q, 1n), 64n) == True{} : Bool}, h)

# a failure moves the next SPEC attempt 1 to 64 batches on
def bump.le(+k: Nat, +b: Nat) -> {Nat.is_le(P.Bk.probe(P.bump(k, b)), Nat.add(b, 64n)) == True{} : Bool}:
  le.addl(b, P.up(P.kinc(k), 1n), 64n, p2.le(P.kinc(k), kinc.le(k)))

def bump.gt(+k: Nat, +b: Nat) -> {Nat.is_le(1n+b, P.Bk.probe(P.bump(k, b))) == True{} : Bool}:
  Ls.le.trans(1n+b, Nat.add(b, 1n), Nat.add(b, P.up(P.kinc(k), 1n)),
    Equal.trans(Bool, Nat.is_le(1n+b, Nat.add(b, 1n)), Nat.is_le(1n+b, 1n+Nat.add(b, 0n)), True{},
      Equal.cong(Nat, Bool, z => Nat.is_le(1n+b, z), Nat.add(b, 1n), 1n+Nat.add(b, 0n), Ls.add.succ(b, 0n)),
      Equal.trans(Bool, Nat.is_le(1n+b, 1n+Nat.add(b, 0n)), Nat.is_le(b, b), True{},
        Equal.cong(Nat, Bool, z => Nat.is_le(b, z), Nat.add(b, 0n), b, Arr.C4.Nat.add_zero(b)),
        Ls.le.refl(b))),
    le.addl(b, 1n, P.up(P.kinc(k), 1n), up.pos(P.kinc(k), 1n, {==})))

def bkk.find(+k: Nat, +probe: Nat, +b: Nat, nf: Bool, h: {Nat.is_le(k, 6n) == True{} : Bool}) -> {Nat.is_le(P.Bk.k(P.bk.find(k, probe, b, nf)), 6n) == True{} : Bool}:
  match nf:
    case True{}:
      kinc.le(k)
    case False{}:
      h

def bkk.spec(+bk: P.Bk, +b: Nat, judged: Bool, unc: Bool, h: {Nat.is_le(P.Bk.k(bk), 6n) == True{} : Bool}) -> {Nat.is_le(P.Bk.k(P.bk.spec(bk, b, judged, unc)), 6n) == True{} : Bool}:
  match judged unc:
    case True{} True{}:
      kinc.le(P.Bk.k(bk))
    case True{} False{}:
      {==}
    case False{} unc:
      h

# the probe stays, or is at most 64 batches on
def eq.refl(+a: Nat) -> {Nat.is_eq(a, a) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      eq.refl(p)

def or.r(+x: Bool, h: {x == True{} : Bool}) -> {Bool.or(False{}, x) == True{} : Bool}:
  h

def or.any(+y: Bool, +x: Bool, h: {x == True{} : Bool}) -> {Bool.or(y, x) == True{} : Bool}:
  match y:
    case True{}:
      {==}
    case False{}:
      h

def prf.find(+k: Nat, +probe: Nat, +b: Nat, nf: Bool) -> {M.pr.ok(P.Bk.probe(P.bk.find(k, probe, b, nf)), probe, b) == True{} : Bool}:
  match nf:
    case True{}:
      or.any(Nat.is_eq(P.Bk.probe(P.bump(k, b)), probe), Nat.is_le(P.Bk.probe(P.bump(k, b)), Nat.add(b, 64n)), bump.le(k, b))
    case False{}:
      Equal.cong(Bool, Bool, z => Bool.or(z, Nat.is_le(probe, Nat.add(b, 64n))), Nat.is_eq(probe, probe), True{}, eq.refl(probe))

def prf.spec(+bk: P.Bk, +probe: Nat, +b: Nat, judged: Bool, unc: Bool, h: {M.pr.ok(P.Bk.probe(bk), probe, b) == True{} : Bool}) -> {M.pr.ok(P.Bk.probe(P.bk.spec(bk, b, judged, unc)), probe, b) == True{} : Bool}:
  match judged unc:
    case True{} True{}:
      or.any(Nat.is_eq(P.Bk.probe(P.bump(P.Bk.k(bk), b)), probe), Nat.is_le(P.Bk.probe(P.bump(P.Bk.k(bk), b)), Nat.add(b, 64n)), bump.le(P.Bk.k(bk), b))
    case True{} False{}:
      h
    case False{} unc:
      h

# One step
# --------

def st.units(+t: Nat, +b: Nat, +beg: Nat, +mode: Bool, +bk: P.Bk, +r: Nat) -> {P.Batch.units(P.Step.bt(P.step(t, b, beg, mode, bk, r))) == P.units(t, P.lo16(r)) : Nat}:
  match bk:
    case P.Bk{+k, +probe}:
      {==}

def st.spec(+t: Nat, +b: Nat, +beg: Nat, +mode: Bool, +bk: P.Bk, +r: Nat) -> {P.Batch.spec(P.Step.bt(P.step(t, b, beg, mode, bk, r))) == mode : Bool}:
  match bk:
    case P.Bk{+k, +probe}:
      {==}

def st.k(+t: Nat, +b: Nat, +beg: Nat, +mode: Bool, +bk: P.Bk, +r: Nat) -> {P.PSt.k(P.Step.st(P.step(t, b, beg, mode, bk, r))) == P.Bk.k(bk) : Nat}:
  match bk:
    case P.Bk{+k, +probe}:
      {==}

def st.probe(+t: Nat, +b: Nat, +beg: Nat, +mode: Bool, +bk: P.Bk, +r: Nat) -> {P.PSt.probe(P.Step.st(P.step(t, b, beg, mode, bk, r))) == P.Bk.probe(bk) : Nat}:
  match bk:
    case P.Bk{+k, +probe}:
      {==}

# the batch begins at beg, the next at its end, and it is batch b
def st.tile(+t: Nat, +b: Nat, +beg: Nat, +mode: Bool, +bk: P.Bk, +r: Nat) -> {Bool.and(Nat.is_eq(P.Batch.beg(P.Step.bt(P.step(t, b, beg, mode, bk, r))), beg), Bool.and(Nat.is_eq(P.PSt.beg(P.Step.st(P.step(t, b, beg, mode, bk, r))), P.Batch.end(P.Step.bt(P.step(t, b, beg, mode, bk, r)))), Nat.is_eq(P.PSt.b(P.Step.st(P.step(t, b, beg, mode, bk, r))), 1n+b))) == True{} : Bool}:
  match bk:
    case P.Bk{+k, +probe}:
      +u = P.units(t, P.lo16(r))
      Arr.BP.and.mk(Nat.is_eq(beg, beg), Bool.and(Nat.is_eq(Nat.add(beg, P.up(19n, u)), Nat.add(beg, P.up(19n, u))), Nat.is_eq(b, b)), eq.refl(beg),
        Arr.BP.and.mk(Nat.is_eq(Nat.add(beg, P.up(19n, u)), Nat.add(beg, P.up(19n, u))), Nat.is_eq(b, b), eq.refl(Nat.add(beg, P.up(19n, u))), eq.refl(b)))

# 1 + a = a + 1
def succ.r(+a: Nat) -> {Nat.is_le(1n+a, Nat.add(a, 1n)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_le(1n+a, Nat.add(a, 1n)), Nat.is_le(1n+a, 1n+Nat.add(a, 0n)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_le(1n+a, z), Nat.add(a, 1n), 1n+Nat.add(a, 0n), Ls.add.succ(a, 0n)),
    Equal.trans(Bool, Nat.is_le(1n+a, 1n+Nat.add(a, 0n)), Nat.is_le(a, a), True{},
      Equal.cong(Nat, Bool, z => Nat.is_le(a, z), Nat.add(a, 0n), a, Arr.C4.Nat.add_zero(a)),
      Ls.le.refl(a)))

# a step's next start is at least one byte on (512 KiB: units >= 1)
def st.move(+t: Nat, +b: Nat, +beg: Nat, +mode: Bool, +bk: P.Bk, +r: Nat) -> {Nat.is_le(1n+beg, P.PSt.beg(P.Step.st(P.step(t, b, beg, mode, bk, r)))) == True{} : Bool}:
  match bk:
    case P.Bk{+k, +probe}:
      +u = P.units(t, P.lo16(r))
      Ls.le.trans(1n+beg, Nat.add(beg, 1n), Nat.add(beg, P.up(19n, u)), succ.r(beg),
        le.addl(beg, 1n, P.up(19n, u), up.pos(19n, u, units.ge(t, P.lo16(r)))))

def eqb(-x: Bool, -y: Bool, e: {x == y : Bool}, h: {y == True{} : Bool}) -> {x == True{} : Bool}:
  Equal.trans(Bool, x, y, True{}, e, h)

def eqf(-x: Bool, -y: Bool, e: {x == y : Bool}, h: {y == False{} : Bool}) -> {x == False{} : Bool}:
  Equal.trans(Bool, x, y, False{}, e, h)

# The plan of one batch
# ---------------------
# plan ends in step for both shapes of sn (NoSeen, Seen); the facts about
# step carry over.

def bkf(+k: Nat, +probe: Nat, +b: Nat, +fd: P.Found) -> P.Bk:
  P.bk.find(k, probe, b, P.nofind(fd))

def bks(+k: Nat, +probe: Nat, +b: Nat, +fd: P.Found, +spec: Bool, +inb: Nat, +out: Nat, +stored: Nat, +sout: Nat) -> P.Bk:
  P.bk.spec(bkf(k, probe, b, fd), b, Bool.and(spec, Bool.not(P.sparse(inb, out, stored))), P.uncovered(sout, out))

def mseen(+k: Nat, +probe: Nat, +b: Nat, +fd: P.Found, +spec: Bool, +inb: Nat, +out: Nat, +stored: Nat, +sout: Nat) -> Bool:
  Bool.and(Bool.not(P.nofind(fd)), Bool.and(Bool.not(P.sparse(inb, out, stored)), Nat.is_le(P.Bk.probe(bks(k, probe, b, fd, spec, inb, out, stored, sout)), b)))

def u16.ok(+t: Nat, +r: Nat) -> {M.u16(P.units(t, r)) == True{} : Bool}:
  Arr.BP.and.mk(Nat.is_le(1n, P.units(t, r)), Nat.is_le(P.units(t, r), 16n), units.ge(t, r), units.le(t, r))

def plan.units(+t: Nat, +b: Nat, +beg: Nat, +k: Nat, +probe: Nat, +r0: Nat, +sn: P.Seen, +fd: P.Found) -> {M.u16(P.Batch.units(P.Step.bt(P.plan(t, P.PSt{b, beg, k, probe, r0}, sn, fd)))) == True{} : Bool}:
  match sn:
    case P.NoSeen{}:
      +s = P.step(t, b, beg, Bool.not(P.nofind(fd)), bkf(k, probe, b, fd), P.PRIOR())
      eqb(M.u16(P.Batch.units(P.Step.bt(s))), M.u16(P.units(t, P.lo16(P.PRIOR()))), Equal.cong(Nat, Bool, z => M.u16(z), P.Batch.units(P.Step.bt(s)), P.units(t, P.lo16(P.PRIOR())), st.units(t, b, beg, Bool.not(P.nofind(fd)), bkf(k, probe, b, fd), P.PRIOR())), u16.ok(t, P.lo16(P.PRIOR())))
    case P.Seen{+spec, +inb, +out, +stored, +sout}:
      +m = mseen(k, probe, b, fd, spec, inb, out, stored, sout)
      +bk2 = bks(k, probe, b, fd, spec, inb, out, stored, sout)
      +r = P.ratio(inb, out, r0)
      +s = P.step(t, b, beg, m, bk2, r)
      eqb(M.u16(P.Batch.units(P.Step.bt(s))), M.u16(P.units(t, P.lo16(r))), Equal.cong(Nat, Bool, z => M.u16(z), P.Batch.units(P.Step.bt(s)), P.units(t, P.lo16(r)), st.units(t, b, beg, m, bk2, r)), u16.ok(t, P.lo16(r)))

# the batch begins at beg, the next at its end, and the next is batch b + 1
def plan.tile(+t: Nat, +b: Nat, +beg: Nat, +k: Nat, +probe: Nat, +r0: Nat, +sn: P.Seen, +fd: P.Found) -> {M.tl(P.plan(t, P.PSt{b, beg, k, probe, r0}, sn, fd), beg, b) == True{} : Bool}:
  match sn:
    case P.NoSeen{}:
      st.tile(t, b, beg, Bool.not(P.nofind(fd)), bkf(k, probe, b, fd), P.PRIOR())
    case P.Seen{+spec, +inb, +out, +stored, +sout}:
      st.tile(t, b, beg, mseen(k, probe, b, fd, spec, inb, out, stored, sout), bks(k, probe, b, fd, spec, inb, out, stored, sout), P.ratio(inb, out, r0))

def plan.move(+t: Nat, +b: Nat, +beg: Nat, +k: Nat, +probe: Nat, +r0: Nat, +sn: P.Seen, +fd: P.Found) -> {Nat.is_le(1n+beg, P.PSt.beg(P.Step.st(P.plan(t, P.PSt{b, beg, k, probe, r0}, sn, fd)))) == True{} : Bool}:
  match sn:
    case P.NoSeen{}:
      st.move(t, b, beg, Bool.not(P.nofind(fd)), bkf(k, probe, b, fd), P.PRIOR())
    case P.Seen{+spec, +inb, +out, +stored, +sout}:
      st.move(t, b, beg, mseen(k, probe, b, fd, spec, inb, out, stored, sout), bks(k, probe, b, fd, spec, inb, out, stored, sout), P.ratio(inb, out, r0))

# k stays at most 6
def plan.k(+t: Nat, +b: Nat, +beg: Nat, +k: Nat, +probe: Nat, +r0: Nat, +sn: P.Seen, +fd: P.Found, h: {Nat.is_le(k, 6n) == True{} : Bool}) -> {Nat.is_le(P.PSt.k(P.Step.st(P.plan(t, P.PSt{b, beg, k, probe, r0}, sn, fd))), 6n) == True{} : Bool}:
  match sn:
    case P.NoSeen{}:
      +bk = bkf(k, probe, b, fd)
      +s = P.step(t, b, beg, Bool.not(P.nofind(fd)), bk, P.PRIOR())
      eqb(Nat.is_le(P.PSt.k(P.Step.st(s)), 6n), Nat.is_le(P.Bk.k(bk), 6n), Equal.cong(Nat, Bool, z => Nat.is_le(z, 6n), P.PSt.k(P.Step.st(s)), P.Bk.k(bk), st.k(t, b, beg, Bool.not(P.nofind(fd)), bk, P.PRIOR())), bkk.find(k, probe, b, P.nofind(fd), h))
    case P.Seen{+spec, +inb, +out, +stored, +sout}:
      +m = mseen(k, probe, b, fd, spec, inb, out, stored, sout)
      +bk = bks(k, probe, b, fd, spec, inb, out, stored, sout)
      +r = P.ratio(inb, out, r0)
      +s = P.step(t, b, beg, m, bk, r)
      eqb(Nat.is_le(P.PSt.k(P.Step.st(s)), 6n), Nat.is_le(P.Bk.k(bk), 6n), Equal.cong(Nat, Bool, z => Nat.is_le(z, 6n), P.PSt.k(P.Step.st(s)), P.Bk.k(bk), st.k(t, b, beg, m, bk, r)), bkk.spec(bkf(k, probe, b, fd), b, Bool.and(spec, Bool.not(P.sparse(inb, out, stored))), P.uncovered(sout, out), bkk.find(k, probe, b, P.nofind(fd), h)))

# the probe stays or moves at most 64 batches past b
def plan.probe(+t: Nat, +b: Nat, +beg: Nat, +k: Nat, +probe: Nat, +r0: Nat, +sn: P.Seen, +fd: P.Found) -> {M.pr.ok(P.PSt.probe(P.Step.st(P.plan(t, P.PSt{b, beg, k, probe, r0}, sn, fd))), probe, b) == True{} : Bool}:
  match sn:
    case P.NoSeen{}:
      +bk = bkf(k, probe, b, fd)
      +s = P.step(t, b, beg, Bool.not(P.nofind(fd)), bk, P.PRIOR())
      eqb(M.pr.ok(P.PSt.probe(P.Step.st(s)), probe, b), M.pr.ok(P.Bk.probe(bk), probe, b), Equal.cong(Nat, Bool, z => M.pr.ok(z, probe, b), P.PSt.probe(P.Step.st(s)), P.Bk.probe(bk), st.probe(t, b, beg, Bool.not(P.nofind(fd)), bk, P.PRIOR())), prf.find(k, probe, b, P.nofind(fd)))
    case P.Seen{+spec, +inb, +out, +stored, +sout}:
      +m = mseen(k, probe, b, fd, spec, inb, out, stored, sout)
      +bk = bks(k, probe, b, fd, spec, inb, out, stored, sout)
      +r = P.ratio(inb, out, r0)
      +s = P.step(t, b, beg, m, bk, r)
      eqb(M.pr.ok(P.PSt.probe(P.Step.st(s)), probe, b), M.pr.ok(P.Bk.probe(bk), probe, b), Equal.cong(Nat, Bool, z => M.pr.ok(z, probe, b), P.PSt.probe(P.Step.st(s)), P.Bk.probe(bk), st.probe(t, b, beg, m, bk, r)), prf.spec(bkf(k, probe, b, fd), probe, b, Bool.and(spec, Bool.not(P.sparse(inb, out, stored))), P.uncovered(sout, out), prf.find(k, probe, b, P.nofind(fd))))

# rule 2: a SPEC batch had finders that found enough
def plan.find(+t: Nat, +b: Nat, +beg: Nat, +k: Nat, +probe: Nat, +r0: Nat, +sn: P.Seen, +fd: P.Found, h: {P.Batch.spec(P.Step.bt(P.plan(t, P.PSt{b, beg, k, probe, r0}, sn, fd))) == True{} : Bool}) -> {P.nofind(fd) == False{} : Bool}:
  match sn:
    case P.NoSeen{}:
      +m = Bool.not(P.nofind(fd))
      not.t(P.nofind(fd), eqb(m, P.Batch.spec(P.Step.bt(P.step(t, b, beg, m, bkf(k, probe, b, fd), P.PRIOR()))), Equal.sym(Bool, P.Batch.spec(P.Step.bt(P.step(t, b, beg, m, bkf(k, probe, b, fd), P.PRIOR()))), m, st.spec(t, b, beg, m, bkf(k, probe, b, fd), P.PRIOR())), h))
    case P.Seen{+spec, +inb, +out, +stored, +sout}:
      +m = mseen(k, probe, b, fd, spec, inb, out, stored, sout)
      +s = P.step(t, b, beg, m, bks(k, probe, b, fd, spec, inb, out, stored, sout), P.ratio(inb, out, r0))
      +hm = eqb(m, P.Batch.spec(P.Step.bt(s)), Equal.sym(Bool, P.Batch.spec(P.Step.bt(s)), m, st.spec(t, b, beg, m, bks(k, probe, b, fd, spec, inb, out, stored, sout), P.ratio(inb, out, r0))), h)
      not.t(P.nofind(fd), Arr.BP.and.l(Bool.not(P.nofind(fd)), Bool.and(Bool.not(P.sparse(inb, out, stored)), Nat.is_le(P.Bk.probe(bks(k, probe, b, fd, spec, inb, out, stored, sout)), b)), hm))

# rules 1 and 4: a SPEC batch after a seen batch had a dense batch b-2, and
# its backoff allows it
def plan.spec(+t: Nat, +b: Nat, +beg: Nat, +k: Nat, +probe: Nat, +r0: Nat, +spec: Bool, +inb: Nat, +out: Nat, +stored: Nat, +sout: Nat, +fd: P.Found, h: {P.Batch.spec(P.Step.bt(P.plan(t, P.PSt{b, beg, k, probe, r0}, P.Seen{spec, inb, out, stored, sout}, fd))) == True{} : Bool}) -> {Bool.and(Bool.not(P.sparse(inb, out, stored)), Nat.is_le(P.PSt.probe(P.Step.st(P.plan(t, P.PSt{b, beg, k, probe, r0}, P.Seen{spec, inb, out, stored, sout}, fd))), b)) == True{} : Bool}:
  +m = mseen(k, probe, b, fd, spec, inb, out, stored, sout)
  +bk = bks(k, probe, b, fd, spec, inb, out, stored, sout)
  +r = P.ratio(inb, out, r0)
  +s = P.step(t, b, beg, m, bk, r)
  +hm = eqb(m, P.Batch.spec(P.Step.bt(s)), Equal.sym(Bool, P.Batch.spec(P.Step.bt(s)), m, st.spec(t, b, beg, m, bk, r)), h)
  +h2 = Arr.BP.and.r(Bool.not(P.nofind(fd)), Bool.and(Bool.not(P.sparse(inb, out, stored)), Nat.is_le(P.Bk.probe(bk), b)), hm)
  eqb(Bool.and(Bool.not(P.sparse(inb, out, stored)), Nat.is_le(P.PSt.probe(P.Step.st(s)), b)), Bool.and(Bool.not(P.sparse(inb, out, stored)), Nat.is_le(P.Bk.probe(bk), b)),
    Equal.cong(Nat, Bool, z => Bool.and(Bool.not(P.sparse(inb, out, stored)), Nat.is_le(z, b)), P.PSt.probe(P.Step.st(s)), P.Bk.probe(bk), st.probe(t, b, beg, m, bk, r)), h2)

# 1 + b <= p: not p <= b
def le.gt.f(+b: Nat, +p: Nat, h: {Nat.is_le(1n+b, p) == True{} : Bool}) -> {Nat.is_le(p, b) == False{} : Bool}:
  match b p:
    case b 0n:
      Arr.C1.Bool.clash.ft({Nat.is_le(0n, b) == False{} : Bool}, h)
    case 0n 1n+(+q):
      {==}
    case 1n+(+c) 1n+(+q):
      le.gt.f(c, q, h)

def F3(+k: Nat, +probe: Nat, +b: Nat, +fd: P.Found, sp: Bool, unc: Bool) -> P.Bk:
  P.bk.spec(bkf(k, probe, b, fd), b, Bool.and(True{}, Bool.not(sp)), unc)

def G3(+k: Nat, +probe: Nat, +b: Nat, +fd: P.Found, +sp: Bool, +unc: Bool) -> Bool:
  Bool.and(Bool.not(P.nofind(fd)), Bool.and(Bool.not(sp), Nat.is_le(P.Bk.probe(F3(k, probe, b, fd, sp, unc)), b)))

# rule 3: a dense SPEC batch b-2 that speculation did not cover makes batch
# b SEQ, and the next SPEC attempt 1 to 64 batches on
def plan.r3(+t: Nat, +b: Nat, +beg: Nat, +k: Nat, +probe: Nat, +r0: Nat, +inb: Nat, +out: Nat, +stored: Nat, +sout: Nat, +fd: P.Found, +hs: {P.sparse(inb, out, stored) == False{} : Bool}, +hu: {P.uncovered(sout, out) == True{} : Bool}) -> {M.r3.ok(P.Batch.spec(P.Step.bt(P.plan(t, P.PSt{b, beg, k, probe, r0}, P.Seen{True{}, inb, out, stored, sout}, fd))), P.PSt.probe(P.Step.st(P.plan(t, P.PSt{b, beg, k, probe, r0}, P.Seen{True{}, inb, out, stored, sout}, fd))), b) == True{} : Bool}:
  +sp = P.sparse(inb, out, stored)
  +unc = P.uncovered(sout, out)
  +m = G3(k, probe, b, fd, sp, unc)
  +bk = F3(k, probe, b, fd, sp, unc)
  +r = P.ratio(inb, out, r0)
  +s = P.step(t, b, beg, m, bk, r)
  +kb = P.Bk.k(bkf(k, probe, b, fd))
  +q = P.Bk.probe(P.bump(kb, b))
  +ep = Equal.trans(Nat, P.Bk.probe(bk), P.Bk.probe(F3(k, probe, b, fd, False{}, unc)), q,
    Equal.cong(Bool, Nat, z => P.Bk.probe(F3(k, probe, b, fd, z, unc)), sp, False{}, hs),
    Equal.cong(Bool, Nat, z => P.Bk.probe(F3(k, probe, b, fd, False{}, z)), unc, True{}, hu))
  +e1 = Equal.trans(Nat, P.PSt.probe(P.Step.st(s)), P.Bk.probe(bk), q, st.probe(t, b, beg, m, bk, r), ep)
  +lo = bump.gt(kb, b)
  +em = Equal.trans(Bool, m, G3(k, probe, b, fd, False{}, unc), Bool.and(Bool.not(P.nofind(fd)), Nat.is_le(q, b)),
    Equal.cong(Bool, Bool, z => G3(k, probe, b, fd, z, unc), sp, False{}, hs),
    Equal.cong(Bool, Bool, z => G3(k, probe, b, fd, False{}, z), unc, True{}, hu))
  +ef = Equal.trans(Bool, Bool.and(Bool.not(P.nofind(fd)), Nat.is_le(q, b)), Bool.and(Bool.not(P.nofind(fd)), False{}), False{},
    Equal.cong(Bool, Bool, z => Bool.and(Bool.not(P.nofind(fd)), z), Nat.is_le(q, b), False{}, le.gt.f(b, q, lo)),
    and.f(Bool.not(P.nofind(fd))))
  +es = Equal.trans(Bool, P.Batch.spec(P.Step.bt(s)), m, False{}, st.spec(t, b, beg, m, bk, r), Equal.trans(Bool, m, Bool.and(Bool.not(P.nofind(fd)), Nat.is_le(q, b)), False{}, em, ef))
  eqb(M.r3.ok(P.Batch.spec(P.Step.bt(s)), P.PSt.probe(P.Step.st(s)), b), M.r3.ok(False{}, q, b),
    Equal.trans(Bool, M.r3.ok(P.Batch.spec(P.Step.bt(s)), P.PSt.probe(P.Step.st(s)), b), M.r3.ok(False{}, P.PSt.probe(P.Step.st(s)), b), M.r3.ok(False{}, q, b),
      Equal.cong(Bool, Bool, z => M.r3.ok(z, P.PSt.probe(P.Step.st(s)), b), P.Batch.spec(P.Step.bt(s)), False{}, es),
      Equal.cong(Nat, Bool, z => M.r3.ok(False{}, z, b), P.PSt.probe(P.Step.st(s)), q, e1)),
    Arr.BP.and.mk(Nat.is_le(1n+b, q), Nat.is_le(q, Nat.add(b, 64n)), lo, bump.le(kb, b)))

# rule 4: a dense SPEC batch b-2 that speculation covered resets k
def plan.reset(+t: Nat, +b: Nat, +beg: Nat, +k: Nat, +probe: Nat, +r0: Nat, +inb: Nat, +out: Nat, +stored: Nat, +sout: Nat, +fd: P.Found, +hs: {P.sparse(inb, out, stored) == False{} : Bool}, +hu: {P.uncovered(sout, out) == False{} : Bool}) -> {P.PSt.k(P.Step.st(P.plan(t, P.PSt{b, beg, k, probe, r0}, P.Seen{True{}, inb, out, stored, sout}, fd))) == 0n : Nat}:
  +sp = P.sparse(inb, out, stored)
  +unc = P.uncovered(sout, out)
  +m = G3(k, probe, b, fd, sp, unc)
  +bk = F3(k, probe, b, fd, sp, unc)
  +r = P.ratio(inb, out, r0)
  +s = P.step(t, b, beg, m, bk, r)
  Equal.trans(Nat, P.PSt.k(P.Step.st(s)), P.Bk.k(bk), 0n, st.k(t, b, beg, m, bk, r),
    Equal.trans(Nat, P.Bk.k(bk), P.Bk.k(F3(k, probe, b, fd, False{}, unc)), 0n,
      Equal.cong(Bool, Nat, z => P.Bk.k(F3(k, probe, b, fd, z, unc)), sp, False{}, hs),
      Equal.cong(Bool, Nat, z => P.Bk.k(F3(k, probe, b, fd, False{}, z)), unc, False{}, hu)))

# Views
# -----

def some.inj(+a: Nat, +b: Nat, e: {Some{a} == Some{b} : Maybe<&2, Nat>}) -> {a == b : Nat}:
  Equal.cong(Maybe<&2, Nat>, Nat, m => Maybe.default(&2, Nat, m, 0n), Some{a}, Some{b}, e)

def none.some(-T: Type, +b: Nat, e: {None{} == Some{b} : Maybe<&2, Nat>}) -> T:
  Arr.C1.Bool.clash.ft(T, Equal.cong(Maybe<&2, Nat>, Bool, m => Maybe.is_some(&2, Nat, m), None{}, Some{b}, e))

def view.f(+x: Nat, +avail: Nat, +size: Nat, +v: Nat, d: Bool, ed: {Nat.is_le(x, avail) == d : Bool}, ha: {Nat.is_le(avail, size) == True{} : Bool}, hv: {Bool.pick(Maybe<&2, Nat>, d, Some{x}, None{}) == Some{v} : Maybe<&2, Nat>}) -> {v == Nat.min(x, size) : Nat}:
  match d:
    case True{}:
      Equal.trans(Nat, v, x, Nat.min(x, size), Equal.sym(Nat, x, v, some.inj(x, v, hv)), Equal.sym(Nat, Nat.min(x, size), x, min.le(x, size, Ls.le.trans(x, avail, size, ed, ha))))
    case False{}:
      none.some({v == Nat.min(x, size) : Nat}, v, hv)

# a view is min(x, size) whenever it is ready, whatever has arrived
def view.ok(+x: Nat, +avail: Nat, +size: Nat, eof: Bool, +v: Nat, +ha: {Nat.is_le(avail, size) == True{} : Bool}, he: {Bool.or(Bool.not(eof), Nat.is_eq(avail, size)) == True{} : Bool}, hv: {P.view.at(x, avail, eof) == Some{v} : Maybe<&2, Nat>}) -> {v == Nat.min(x, size) : Nat}:
  match eof:
    case True{}:
      +ea = eq.true(avail, size, he)
      Equal.trans(Nat, v, Nat.min(x, avail), Nat.min(x, size), Equal.sym(Nat, Nat.min(x, avail), v, some.inj(Nat.min(x, avail), v, hv)), Equal.cong(Nat, Nat, z => Nat.min(x, z), avail, size, ea))
    case False{}:
      view.f(x, avail, size, v, Nat.is_le(x, avail), {==}, ha, hv)

# The fold reaches the end (lemma E)
# ----------------------------------

def le.add.r(+x: Nat, +y: Nat, +f: Nat, h: {Nat.is_le(x, y) == True{} : Bool}) -> {Nat.is_le(Nat.add(x, f), Nat.add(y, f)) == True{} : Bool}:
  match x y:
    case 0n y:
      Ls.le.addl(y, f)
    case 1n+(+p) 0n:
      Arr.C1.Bool.clash.ft({Nat.is_le(Nat.add(1n+p, f), Nat.add(0n, f)) == True{} : Bool}, h)
    case 1n+(+p) 1n+(+q):
      le.add.r(p, q, f, h)

# with size <= beg + fuel, the fold reaches size: each batch moves on
def done.go(fuel: Nat, +t: Nat, +st: P.PSt, +size: Nat, +obs: List<&2, P.Seen>, +fnd: List<&2, P.Found>, +pspec: Bool, +acc: List<&2, P.Batch>, c: Bool, hc: {Nat.is_le(size, P.PSt.beg(st)) == c : Bool}, hi: {Nat.is_le(size, Nat.add(P.PSt.beg(st), fuel)) == True{} : Bool}) -> {P.Pl.ok(P.run(fuel, t, st, size, obs, fnd, pspec, acc, c)) == True{} : Bool}:
  match fuel st c:
    case 0n st c:
      Equal.trans(Bool, c, Nat.is_le(size, P.PSt.beg(st)), True{}, Equal.sym(Bool, Nat.is_le(size, P.PSt.beg(st)), c, hc),
        eqb(Nat.is_le(size, P.PSt.beg(st)), Nat.is_le(size, Nat.add(P.PSt.beg(st), 0n)), Equal.cong(Nat, Bool, z => Nat.is_le(size, z), P.PSt.beg(st), Nat.add(P.PSt.beg(st), 0n), Equal.sym(Nat, Nat.add(P.PSt.beg(st), 0n), P.PSt.beg(st), Arr.C4.Nat.add_zero(P.PSt.beg(st)))), hi))
    case 1n+(+f) st True{}:
      {==}
    case 1n+(+f) P.PSt{+b, +beg, +k, +probe, +r0} False{}:
      +s = P.plan(t, P.PSt{b, beg, k, probe, r0}, P.seen.of(b, obs), P.found.of(b, pspec, fnd))
      +b2 = P.PSt.beg(P.Step.st(s))
      +hm = plan.move(t, b, beg, k, probe, r0, P.seen.of(b, obs), P.found.of(b, pspec, fnd))
      +h1 = eqb(Nat.is_le(size, Nat.add(1n+beg, f)), Nat.is_le(size, Nat.add(beg, 1n+f)), Equal.cong(Nat, Bool, z => Nat.is_le(size, z), 1n+Nat.add(beg, f), Nat.add(beg, 1n+f), Equal.sym(Nat, Nat.add(beg, 1n+f), 1n+Nat.add(beg, f), Ls.add.succ(beg, f))), hi)
      +h2 = Ls.le.trans(size, Nat.add(1n+beg, f), Nat.add(b2, f), h1, le.add.r(1n+beg, b2, f, hm))
      done.go(f, t, P.Step.st(s), size, obs, fnd, P.Batch.spec(P.Step.bt(s)), Con{P.Step.bt(s), acc}, Nat.is_le(size, b2), {==}, h2)

# the planner's fold on an input of size bytes reaches its end
def plans.done(+t: Nat, +size: Nat, +obs: List<&2, P.Seen>, +fnd: List<&2, P.Found>) -> {P.Pl.ok(P.plans(t, size, obs, fnd)) == True{} : Bool}:
  done.go(1n+size, t, P.init(), size, obs, fnd, False{}, [], Nat.is_le(size, 0n), {==}, Ls.le.succ(size, size, Ls.le.refl(size)))
