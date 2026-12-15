# The planner of the parallel gzip decoder (PAR-PLAN.md 1.2): batches of N
# regions, their chunk size, their mode (SPEC or SEQ), the backoff, the
# memory caps and the views. A pure function of what the chain saw (batch
# b-2's counts), what the finders saw (batch b-1's counts) and the budget
# constant. There is no thread count anywhere: the plan, the regions, the
# stops and the views are the same however the work is scheduled. The chain
# re-verifies everything, so the planner never enters par_inflate_eq;
# LAWS.bend states its bounds (plan_*), proof/plan.bend proves them.
# Positions and counts are Nats (native 64-bit words when compiled), so
# no rule can wrap.
import Base

# Budget (bytes)
# --------------
# B covers everything the decoder allocates beyond the input: finder and
# trial scratch, three known-window segments, the input window and the
# speculative segments of two batches in flight, N each, of CAP bytes
# (16-bit output counts double). With P = 1 (a segment that fills its cap
# pauses and the chain goes on sequentially), a Bend batch keeps at most N
# speculative segments live, so 2 N CAP is the worst case.
def BUDGET() -> U32:
  100663296

# a known-window segment's output cap
def KCAP() -> U32:
  2097152

# one known-window segment: its output, a 32 KiB window, state
def KMEM() -> U32:
  2228224

# the input window: N chunks of up to 1 MiB, a view margin, 1 MiB
def INWIN() -> U32:
  9961472

# finder and trial scratch
def SCRATCH() -> U32:
  4718592

def FIXED() -> U32:
  ((SCRATCH() + (KMEM() * 3 : U32) : U32) + INWIN() : U32)

# a speculative segment's memory cap: (B - fixed) / 2N
def CAP() -> U32:
  U32.div((BUDGET() - FIXED() : U32), 16)

# the target output of a chunk: a third of the cap
def TOUT() -> U32:
  U32.div(CAP(), 3)

# regions per batch
def NREG() -> Nat:
  8n

# v doubled k times: v 2^k
def up(k: Nat, +v: Nat) -> Nat:
  match k:
    case 0n:
      v
    case 1n+p:
      up(p, Nat.double(v))

# What the chain and the finders saw
# ----------------------------------

# a batch as the chain accepted it: SPEC or not, compressed bytes, output
# bytes, bytes from stored blocks, output from accepted speculation
type Seen is Data:
  NoSeen{}
  Seen{spec: Bool, inb: Nat, out: Nat, stored: Nat, sout: Nat}

# a SPEC batch's finders: regions (past the input end not counted), keys
# found
type Found is Data:
  NoFound{}
  Found{ne: Nat, nf: Nat}

# Chunk size
# ----------
# cs = units 64 KiB, units = clamp(tout 16 / r16 / 64 KiB, 1, 16): chunks
# whose 16-bit output usually fits the cap, whatever the data's ratio.
# r16 is batch b-2's output/input ratio, x16 fixed point (prior 4:1), at
# least 16.

def clamp.lo(+x: Nat, +lo: Nat, c: Bool) -> Nat:
  match c:
    case True{}:
      lo
    case False{}:
      x

def clamp.hi(+x: Nat, +hi: Nat, c: Bool) -> Nat:
  match c:
    case True{}:
      hi
    case False{}:
      x

def clamp(+x: Nat, +lo: Nat, +hi: Nat) -> Nat:
  +y = clamp.lo(x, lo, Nat.is_lt(x, lo))
  clamp.hi(y, hi, Nat.is_lt(hi, y))

def PRIOR() -> Nat:
  64n

def ratio.if(+inb: Nat, +out: Nat, +r0: Nat, z: Bool) -> Nat:
  match z:
    case True{}:
      r0
    case False{}:
      Nat.div(Nat.mul(out, 16n), inb)

# out 16 / in, the previous batch's ratio when in is 0
def ratio(+inb: Nat, +out: Nat, +r0: Nat) -> Nat:
  ratio.if(inb, out, r0, Nat.is_eq(inb, 0n))

# the target output x16: the planner takes it as an argument t16 (the
# value is a constant, T16, given at the top), so no proof unfolds it
def T16() -> Nat:
  Nat.mul(U32.to_nat(TOUT()), 16n)

def units(+t16: Nat, +r16: Nat) -> Nat:
  clamp(Nat.div(Nat.div(t16, r16), 65536n), 1n, 16n)

# Mode
# ----
# Batch b is SEQ when one of these holds, else SPEC:
# 1. sparse: (in - stored) 12 < out in batch b-2 (memory-bound data);
# 2. nofind: under a quarter of batch b-1's regions found a key (with at
#    least 4 regions);
# 3. uncovered: batch b-2 was SPEC and under half of its output came from
#    accepted speculation;
# 4. backoff: each failure of rule 2 or 3 moves the next SPEC attempt to
#    b + 2^k, k counting failures (at most 6); a SPEC batch that covers
#    resets k.

def sparse(+inb: Nat, +out: Nat, +stored: Nat) -> Bool:
  Nat.is_lt(Nat.mul(Nat.sub(inb, stored), 12n), out)

def nofind(fd: Found) -> Bool:
  match fd:
    case NoFound{}:
      False{}
    case Found{+ne, +nf}:
      Bool.and(Nat.is_le(4n, ne), Nat.is_lt(Nat.mul(nf, 4n), ne))

def uncovered(+sout: Nat, +out: Nat) -> Bool:
  Nat.is_lt(Nat.mul(sout, 2n), out)

# the backoff: failures k and the next batch that may be SPEC
type Bk is Data:
  Bk{k: Nat, probe: Nat}

def Bk.k(bk: Bk) -> Nat:
  match bk:
    case Bk{+k, +probe}:
      k

def Bk.probe(bk: Bk) -> Nat:
  match bk:
    case Bk{+k, +probe}:
      probe

def kinc.if(+k: Nat, c: Bool) -> Nat:
  match c:
    case True{}:
      1n+k
    case False{}:
      6n

def kinc(+k: Nat) -> Nat:
  kinc.if(k, Nat.is_lt(k, 6n))

# one more failure at batch b
def bump(+k: Nat, +b: Nat) -> Bk:
  +k2 = kinc(k)
  Bk{k2, Nat.add(b, up(k2, 1n))}

# rule 2's failure
def bk.find(+k: Nat, +probe: Nat, +b: Nat, nf: Bool) -> Bk:
  match nf:
    case True{}:
      bump(k, b)
    case False{}:
      Bk{k, probe}

def bk.cov(+k: Nat, +probe: Nat, +b: Nat, unc: Bool) -> Bk:
  match unc:
    case True{}:
      bump(k, b)
    case False{}:
      Bk{0n, probe}

# rule 3, judged on a dense SPEC batch only
def bk.spec(+bk: Bk, +b: Nat, judged: Bool, unc: Bool) -> Bk:
  match judged:
    case True{}:
      bk.cov(Bk.k(bk), Bk.probe(bk), b, unc)
    case False{}:
      bk

# The plan of one batch
# ---------------------

# planner state: the batch, where it begins, the backoff, the last ratio
type PSt is Data:
  PSt{b: Nat, beg: Nat, k: Nat, probe: Nat, r16: Nat}

# a batch: its index, mode, start, chunk size in 64 KiB units, ratio
type Batch is Data:
  Batch{b: Nat, spec: Bool, beg: Nat, units: Nat, r16: Nat}

type Step is Data:
  Step{bt: Batch, st: PSt}

def PSt.beg(st: PSt) -> Nat:
  match st:
    case PSt{+b, +beg, +k, +probe, +r16}:
      beg

def PSt.k(st: PSt) -> Nat:
  match st:
    case PSt{+b, +beg, +k, +probe, +r16}:
      k

def PSt.probe(st: PSt) -> Nat:
  match st:
    case PSt{+b, +beg, +k, +probe, +r16}:
      probe

def Batch.spec(bt: Batch) -> Bool:
  match bt:
    case Batch{+b, +spec, +beg, +units, +r16}:
      spec

def Batch.beg(bt: Batch) -> Nat:
  match bt:
    case Batch{+b, +spec, +beg, +units, +r16}:
      beg

def Batch.units(bt: Batch) -> Nat:
  match bt:
    case Batch{+b, +spec, +beg, +units, +r16}:
      units

# a chunk's size in bytes: units 64 KiB
def Batch.cs(bt: Batch) -> Nat:
  up(16n, Batch.units(bt))

# where region i (below NREG) of the batch begins
def Batch.region(+bt: Batch, +i: Nat) -> Nat:
  Nat.add(Batch.beg(bt), Nat.mul(i, Batch.cs(bt)))

# where the batch ends: N regions on, N cs = units 2^19
def Batch.end(+bt: Batch) -> Nat:
  Nat.add(Batch.beg(bt), up(19n, Batch.units(bt)))

def Step.bt(s: Step) -> Batch:
  match s:
    case Step{bt, st}:
      bt

def Step.st(s: Step) -> PSt:
  match s:
    case Step{bt, st}:
      st

def lo16.if(+r: Nat, c: Bool) -> Nat:
  match c:
    case True{}:
      16n
    case False{}:
      r

def lo16(+r: Nat) -> Nat:
  lo16.if(r, Nat.is_lt(r, 16n))

def step.mk(+t16: Nat, +b: Nat, +beg: Nat, mode: Bool, +k: Nat, +probe: Nat, +r16: Nat) -> Step:
  +u = units(t16, r16)
  Step{Batch{b, mode, beg, u, r16}, PSt{1n+b, Nat.add(beg, up(19n, u)), k, probe, r16}}

def step(+t16: Nat, +b: Nat, +beg: Nat, mode: Bool, bk: Bk, +r: Nat) -> Step:
  match bk:
    case Bk{+k, +probe}:
      step.mk(t16, b, beg, mode, k, probe, lo16(r))

def plan.go(+t16: Nat, +b: Nat, +beg: Nat, +r0: Nat, +nf: Bool, bk: Bk, sn: Seen) -> Step:
  match sn:
    case NoSeen{}:
      step(t16, b, beg, Bool.not(nf), bk, PRIOR())
    case Seen{+spec, +inb, +out, +stored, +sout}:
      +sp = sparse(inb, out, stored)
      +bk2 = bk.spec(bk, b, Bool.and(spec, Bool.not(sp)), uncovered(sout, out))
      step(t16, b, beg, Bool.and(Bool.not(nf), Bool.and(Bool.not(sp), Nat.is_le(Bk.probe(bk2), b))), bk2, ratio(inb, out, r0))

# batch st.b's plan from batch b-2's counts sn (NoSeen for b < 2) and
# batch b-1's finds fd (NoFound when b-1 was SEQ or there is none); t16 is
# T16()
def plan(+t16: Nat, st: PSt, sn: Seen, fd: Found) -> Step:
  match st:
    case PSt{+b, +beg, +k, +probe, +r0}:
      +nf = nofind(fd)
      plan.go(t16, b, beg, r0, nf, bk.find(k, probe, b, nf), sn)

def init() -> PSt:
  PSt{0n, 0n, 0n, 0n, PRIOR()}

# Caps and views
# --------------

# per chunk: 16-bit output above 24 times its input, after at least 256 K
# elements, pauses the chunk (the chain continues sequentially)
def pause(+out16: Nat, +inb: Nat) -> Bool:
  Bool.and(Nat.is_le(262144n, out16), Nat.is_lt(Nat.mul(inb, 24n), out16))

# the view margin past a stop
def LVIEW() -> Nat:
  up(19n, 1n)

# A decode reads a fixed prefix of the input: a speculative chunk up to
# its stop + 512 KiB, a known-window segment up to start + 2 KCAP +
# 512 KiB, a trial up to its region's end + 512 KiB. A view x is used
# once avail > x bytes have arrived, or the input has ended (then the
# whole input, avail bytes, is known): it is min(x, size) either way, so
# arrival timing (stdin streaming) changes nothing.
def view.at(+x: Nat, +avail: Nat, eof: Bool) -> Maybe<&2, Nat>:
  match eof:
    case True{}:
      Some{Nat.min(x, avail)}
    case False{}:
      Bool.pick(Maybe<&2, Nat>, Nat.is_le(x, avail), Some{x}, None{})

def view.spec(+stop: Nat) -> Nat:
  Nat.add(stop, LVIEW())

def view.known(+start: Nat) -> Nat:
  Nat.add(start, Nat.add(Nat.double(U32.to_nat(KCAP())), LVIEW()))

def view.trial(+rend: Nat) -> Nat:
  Nat.add(rend, LVIEW())

# The planner's fold
# ------------------
# The batches from st on, until the input's size: what the chain saw in
# batch c is obs[c], what batch c's finders saw fnd[c]. ok says the
# batches reached the input's end within the fuel; acc holds the batches
# so far, the last first.

type Pl is Data:
  Pl{bs: List<&2, Batch>, ok: Bool}

def Pl.ok(p: Pl) -> Bool:
  match p:
    case Pl{bs, +ok}:
      ok

def seen.of(+b: Nat, +obs: List<&2, Seen>) -> Seen:
  match b:
    case 0n:
      NoSeen{}
    case 1n:
      NoSeen{}
    case 2n+c:
      Maybe.default(&2, Seen, List.get(&2, Seen, obs, c), NoSeen{})

def found.of(+b: Nat, +pspec: Bool, +fnd: List<&2, Found>) -> Found:
  match b:
    case 0n:
      NoFound{}
    case 1n+c:
      Bool.pick(Found, pspec, Maybe.default(&2, Found, List.get(&2, Found, fnd, c), NoFound{}), NoFound{})

def PSt.b(st: PSt) -> Nat:
  match st:
    case PSt{+b, +beg, +k, +probe, +r16}:
      b

# c: the batches reached the input's end
def run(fuel: Nat, +t16: Nat, +st: PSt, +size: Nat, +obs: List<&2, Seen>, +fnd: List<&2, Found>, +pspec: Bool, acc: List<&2, Batch>, c: Bool) -> Pl:
  match fuel c:
    case 0n c:
      Pl{List.reverse(&2, Batch, acc), c}
    case 1n+f True{}:
      Pl{List.reverse(&2, Batch, acc), True{}}
    case 1n+f False{}:
      +s = plan(t16, st, seen.of(PSt.b(st), obs), found.of(PSt.b(st), pspec, fnd))
      +st2 = Step.st(s)
      +bt = Step.bt(s)
      run(f, t16, st2, size, obs, fnd, Batch.spec(bt), Con{bt, acc}, Nat.is_le(size, PSt.beg(st2)))

# every batch of an input of size bytes, for the target t16 (T16()); one
# batch per fuel step, size + 1 steps (each batch moves at least 512 KiB,
# so the fuel is never short)
def plans(+t16: Nat, +size: Nat, +obs: List<&2, Seen>, +fnd: List<&2, Found>) -> Pl:
  run(1n+size, t16, init(), size, obs, fnd, False{}, [], Nat.is_le(size, 0n))
