# Spec-level laws for parallel gzip decoding (PAR-PLAN.md). PROOF.bend
# proves each with a def of the same name. They hold of SPEC.bend's
# relational DEFLATE and gzip specs alone, for every decoder; the
# implementation's laws (par_inflate == seq_inflate) build on them.
import Base
import ../deflate/SPEC.bend as S
import ../gzip-frame/SPEC.bend as G
import ../crc32/crc32.bend as Crc32
import ./specx.bend as X
import ./plan.bend as P
import ./specm.bend as M
import ./resolve.bend as R
import ../byte-words/words.bend as Words
import ../proof-kit/array.bend as Arr
import ../byte-words/lists.bend as BL
import ../proof-kit/packed.bend as Pk
import ./par/drive.bend as Dv

# Blocks split after any n non-final blocks: a run of n blocks to mid,
# then blocks from mid to the same end (a cut at a non-final boundary).
law blocks_split:
  for out: List<&2, U32>
  for bits: List<&2, Bool>
  for out2: List<&2, U32>
  for rest: List<&2, Bool>
  for v: S.Blocks<out, bits, out2, rest>
  for n: Nat
  for hn: {Nat.is_le(n, X.more(out, bits, out2, rest, v)) == True{} : Bool}
  X.Split<out, bits, out2, rest, n>

# A run of blocks, then blocks, is blocks.
law blocks_join:
  for out: List<&2, U32>
  for bits: List<&2, Bool>
  for mid: List<&2, U32>
  for b2: List<&2, Bool>
  for out2: List<&2, U32>
  for rest: List<&2, Bool>
  for r: X.Run<out, bits, mid, b2>
  for k: S.Blocks<mid, b2, out2, rest>
  S.Blocks<out, bits, out2, rest>

# Runs compose.
law run_app:
  for out: List<&2, U32>
  for bits: List<&2, Bool>
  for mid: List<&2, U32>
  for b2: List<&2, Bool>
  for out2: List<&2, U32>
  for rest: List<&2, Bool>
  for r: X.Run<out, bits, mid, b2>
  for k: X.Run<mid, b2, out2, rest>
  X.Run<out, bits, out2, rest>

# Prefix extension: blocks after o decode the same after h ++ o.
law blocks_ext:
  for h: List<&2, U32>
  for o: List<&2, U32>
  for bits: List<&2, Bool>
  for o2: List<&2, U32>
  for rest: List<&2, Bool>
  for kd: S.Blocks<o, bits, o2, rest>
  S.Blocks<List.append(&2, U32, h, o), bits, List.append(&2, U32, h, o2), rest>

# Prefix extension, for a run.
law run_ext:
  for h: List<&2, U32>
  for o: List<&2, U32>
  for bits: List<&2, Bool>
  for o2: List<&2, U32>
  for rest: List<&2, Bool>
  for r: X.Run<o, bits, o2, rest>
  X.Run<List.append(&2, U32, h, o), bits, List.append(&2, U32, h, o2), rest>

# Decoding only appends.
law blocks_grow:
  for o: List<&2, U32>
  for bits: List<&2, Bool>
  for o2: List<&2, U32>
  for rest: List<&2, Bool>
  for kd: S.Blocks<o, bits, o2, rest>
  X.Grow<o, o2>

# Decoding only appends, for a run.
law run_grow:
  for o: List<&2, U32>
  for bits: List<&2, Bool>
  for o2: List<&2, U32>
  for rest: List<&2, Bool>
  for r: X.Run<o, bits, o2, rest>
  X.Grow<o, o2>

# Every distance SPEC.bend allows is at most 32768.
law dist_le:
  for dc: U32
  for f: U32
  for b3: List<&2, Bool>
  for b4: List<&2, Bool>
  for hd: {U32.is_lt(dc, 30) == True{} : Bool}
  for fb: S.Bits<S.dist_extra(dc), b3, f, b4>
  {Nat.is_le(U32.to_nat(S.distance(dc, f)), 32768n) == True{} : Bool}

# Prefix extension, converse: blocks after h ++ o, with at least 32768
# elements in o, are blocks after o alone, h before their output.
law blocks_window:
  for h: List<&2, U32>
  for o: List<&2, U32>
  for bits: List<&2, Bool>
  for o2: List<&2, U32>
  for rest: List<&2, Bool>
  for kd: S.Blocks<List.append(&2, U32, h, o), bits, o2, rest>
  for hw: {Nat.is_le(32768n, List.length(&2, U32, o)) == True{} : Bool}
  X.WinB<h, o, bits, o2, rest>

# The same, for a run.
law run_window:
  for h: List<&2, U32>
  for o: List<&2, U32>
  for bits: List<&2, Bool>
  for o2: List<&2, U32>
  for rest: List<&2, Bool>
  for r: X.Run<List.append(&2, U32, h, o), bits, o2, rest>
  for hw: {Nat.is_le(32768n, List.length(&2, U32, o)) == True{} : Bool}
  X.WinR<h, o, bits, o2, rest>

# History replacement: resolving markers with a window w commutes with
# decoding. Forward: a decode over markers m maps to one over rmap(w, m).
law blocks_subst:
  for w: List<&2, U32>
  for m: List<&2, U32>
  for bits: List<&2, Bool>
  for m2: List<&2, U32>
  for rest: List<&2, Bool>
  for kd: S.Blocks<m, bits, m2, rest>
  S.Blocks<X.rmap(w, m), bits, X.rmap(w, m2), rest>

# History replacement forward, for a run.
law run_subst:
  for w: List<&2, U32>
  for m: List<&2, U32>
  for bits: List<&2, Bool>
  for m2: List<&2, U32>
  for rest: List<&2, Bool>
  for r: X.Run<m, bits, m2, rest>
  X.Run<X.rmap(w, m), bits, X.rmap(w, m2), rest>

# History replacement backward: every decode after rmap(w, m) is the
# image of one after m.
law blocks_unsubst:
  for w: List<&2, U32>
  for m: List<&2, U32>
  for o: List<&2, U32>
  for eo: {X.rmap(w, m) == o : List<&2, U32>}
  for bits: List<&2, Bool>
  for o2: List<&2, U32>
  for rest: List<&2, Bool>
  for kd: S.Blocks<o, bits, o2, rest>
  X.SubB<w, m, bits, o2, rest>

# History replacement backward, for a run.
law run_unsubst:
  for w: List<&2, U32>
  for m: List<&2, U32>
  for o: List<&2, U32>
  for eo: {X.rmap(w, m) == o : List<&2, U32>}
  for bits: List<&2, Bool>
  for o2: List<&2, U32>
  for rest: List<&2, Bool>
  for r: X.Run<o, bits, o2, rest>
  X.SubR<w, m, bits, o2, rest>

# The marker window resolves to the window itself.
law marks_resolve:
  for w: List<&2, U32>
  for n: Nat
  for hn: {List.length(&2, U32, w) == n : Nat}
  for hb: {Nat.is_le(n, 32768n) == True{} : Bool}
  {X.rmap(w, X.marks(n)) == w : List<&2, U32>}

# Invalid marker => out-of-range reference: a decode from a history all
# ok (bytes, and markers at least lo) writes only ok elements. A chunk
# decoded after marks(32768) whose real history has only n bytes: lo =
# 256 + 32768 - n, so a marker below lo in its output (invalid) means
# some reference reached before the real history.
law blocks_valid:
  for lo: U32
  for o: List<&2, U32>
  for bits: List<&2, Bool>
  for o2: List<&2, U32>
  for rest: List<&2, Bool>
  for kd: S.Blocks<o, bits, o2, rest>
  for ha: {X.allok(lo, o) == True{} : Bool}
  {X.allok(lo, o2) == True{} : Bool}

# The same, for a run.
law run_valid:
  for lo: U32
  for o: List<&2, U32>
  for bits: List<&2, Bool>
  for o2: List<&2, U32>
  for rest: List<&2, Bool>
  for r: X.Run<o, bits, o2, rest>
  for ha: {X.allok(lo, o) == True{} : Bool}
  {X.allok(lo, o2) == True{} : Bool}

# Out-of-range reference => invalid marker: blocks after J ++ g, no
# element of J ok, whose output after J is all ok, never read J: they
# are blocks after g alone, J before their output.
law blocks_back:
  for h: List<&2, U32>
  for o: List<&2, U32>
  for bits: List<&2, Bool>
  for o2: List<&2, U32>
  for rest: List<&2, Bool>
  for kd: S.Blocks<List.append(&2, U32, h, o), bits, o2, rest>
  for lo: U32
  for hJ: {X.allbad(lo, h) == True{} : Bool}
  for z: List<&2, U32>
  for eW: {o2 == List.append(&2, U32, h, z) : List<&2, U32>}
  for hz: {X.allok(lo, z) == True{} : Bool}
  X.WinB<h, o, bits, o2, rest>

# The same, for a run.
law run_back:
  for h: List<&2, U32>
  for o: List<&2, U32>
  for bits: List<&2, Bool>
  for o2: List<&2, U32>
  for rest: List<&2, Bool>
  for r: X.Run<List.append(&2, U32, h, o), bits, o2, rest>
  for lo: U32
  for hJ: {X.allbad(lo, h) == True{} : Bool}
  for z: List<&2, U32>
  for eW: {o2 == List.append(&2, U32, h, z) : List<&2, U32>}
  for hz: {X.allok(lo, z) == True{} : Bool}
  X.WinR<h, o, bits, o2, rest>

# Blocks from bytes write bytes.
law blocks_bytes:
  for o: List<&2, U32>
  for bits: List<&2, Bool>
  for o2: List<&2, U32>
  for rest: List<&2, Bool>
  for kd: S.Blocks<o, bits, o2, rest>
  for hb: {S.is_bytes(o) == True{} : Bool}
  {S.is_bytes(o2) == True{} : Bool}

# Member reset: a member's stream decodes the same after any history
# (window, markers, an earlier member) and writes bytes.
law member_reset:
  for bytes: List<&2, U32>
  for out: List<&2, U32>
  for tail: List<&2, U32>
  for v: S.Inflate<bytes, out, tail>
  for h: List<&2, U32>
  X.Reset<bytes, h, out>

# A gzip file's members split at every member boundary.
law members_split:
  for b: List<&2, U32>
  for out: List<&2, U32>
  for t: List<&2, U32>
  for k: G.Members<b, out, t>
  for n: Nat
  for hn: {Nat.is_le(n, X.mlen(b, out, t, k)) == True{} : Bool}
  X.MSplit<b, out, t, n>

# Members, then members, are members.
law members_join:
  for b: List<&2, U32>
  for o1: List<&2, U32>
  for r: List<&2, U32>
  for o2: List<&2, U32>
  for t: List<&2, U32>
  for k1: G.Members<b, o1, r>
  for k2: G.Members<r, o2, t>
  G.Members<b, List.append(&2, U32, o1, o2), t>

# A gzip file is its members, then nothing.
law gzip_members:
  for b: List<&2, U32>
  for out: List<&2, U32>
  for g: G.Gzip<b, out>
  G.Members<b, out, []>

# CRC-32 of a concatenation from the CRCs of its pieces.
law crc_combine:
  for prior: U32
  for xs: List<&2, U32>
  for ys: List<&2, U32>
  {Crc32.list(prior, List.append(&2, U32, xs, ys)) == U32.xor(X.crc_shift(List.length(&2, U32, ys), Crc32.list(prior, xs)), Crc32.list(0, ys)) : U32}

# The planner (plan.bend, PAR-PLAN.md 1.2). P.plans takes the input's size
# and the statistics the chain has (batch b-2's, batch b-1's finds) and
# nothing else: no thread count, so every thread count gets the same plan.
# t is tout * 16 (P.T16()), a parameter so that checks keep it symbolic.

# The budget: 2 N cap (N = 8) plus the fixed part fits in B, and cap is at
# least 1 MiB.
law plan_budget:
  {Bool.and(U32.is_le(((P.CAP() * 16 : U32) + P.FIXED() : U32), P.BUDGET()), U32.is_le(1048576, P.CAP())) == True{} : Bool}

# A batch's regions are 1 to 16 units of 64 KiB (64 KiB to 1 MiB).
law plan_units:
  for t: Nat
  for b: Nat
  for beg: Nat
  for k: Nat
  for probe: Nat
  for r0: Nat
  for sn: P.Seen
  for fd: P.Found
  {M.u16(P.Batch.units(P.Step.bt(P.plan(t, P.PSt{b, beg, k, probe, r0}, sn, fd)))) == True{} : Bool}

# Batch b starts at beg, the next starts at its end, and is batch b + 1.
law plan_tiles:
  for t: Nat
  for b: Nat
  for beg: Nat
  for k: Nat
  for probe: Nat
  for r0: Nat
  for sn: P.Seen
  for fd: P.Found
  {M.tl(P.plan(t, P.PSt{b, beg, k, probe, r0}, sn, fd), beg, b) == True{} : Bool}

# Every batch moves forward.
law plan_moves:
  for t: Nat
  for b: Nat
  for beg: Nat
  for k: Nat
  for probe: Nat
  for r0: Nat
  for sn: P.Seen
  for fd: P.Found
  {Nat.is_le(1n+beg, P.PSt.beg(P.Step.st(P.plan(t, P.PSt{b, beg, k, probe, r0}, sn, fd)))) == True{} : Bool}

# Rule 4's backoff: k stays at most 6 (a step of at most 64 batches) ...
law plan_backoff:
  for t: Nat
  for b: Nat
  for beg: Nat
  for k: Nat
  for probe: Nat
  for r0: Nat
  for sn: P.Seen
  for fd: P.Found
  for h: {Nat.is_le(k, 6n) == True{} : Bool}
  {Nat.is_le(P.PSt.k(P.Step.st(P.plan(t, P.PSt{b, beg, k, probe, r0}, sn, fd))), 6n) == True{} : Bool}

# ... and the next SPEC attempt is unchanged or at most 64 batches ahead.
law plan_probe:
  for t: Nat
  for b: Nat
  for beg: Nat
  for k: Nat
  for probe: Nat
  for r0: Nat
  for sn: P.Seen
  for fd: P.Found
  {M.pr.ok(P.PSt.probe(P.Step.st(P.plan(t, P.PSt{b, beg, k, probe, r0}, sn, fd))), probe, b) == True{} : Bool}

# Rule 2: a SPEC batch had finds in at least 1/4 of batch b-1's regions.
law plan_spec_find:
  for t: Nat
  for b: Nat
  for beg: Nat
  for k: Nat
  for probe: Nat
  for r0: Nat
  for sn: P.Seen
  for fd: P.Found
  for h: {P.Batch.spec(P.Step.bt(P.plan(t, P.PSt{b, beg, k, probe, r0}, sn, fd))) == True{} : Bool}
  {P.nofind(fd) == False{} : Bool}

# Rules 1 and 4: a SPEC batch had a dense batch b-2 and is past its probe.
law plan_spec_seen:
  for t: Nat
  for b: Nat
  for beg: Nat
  for k: Nat
  for probe: Nat
  for r0: Nat
  for spec: Bool
  for inb: Nat
  for out: Nat
  for stored: Nat
  for sout: Nat
  for fd: P.Found
  for h: {P.Batch.spec(P.Step.bt(P.plan(t, P.PSt{b, beg, k, probe, r0}, P.Seen{spec, inb, out, stored, sout}, fd))) == True{} : Bool}
  {Bool.and(Bool.not(P.sparse(inb, out, stored)), Nat.is_le(P.PSt.probe(P.Step.st(P.plan(t, P.PSt{b, beg, k, probe, r0}, P.Seen{spec, inb, out, stored, sout}, fd))), b)) == True{} : Bool}

# Rule 3: a dense SPEC batch b-2 that speculation did not cover makes
# batch b SEQ and backs off 1 to 64 batches.
law plan_rule3:
  for t: Nat
  for b: Nat
  for beg: Nat
  for k: Nat
  for probe: Nat
  for r0: Nat
  for inb: Nat
  for out: Nat
  for stored: Nat
  for sout: Nat
  for fd: P.Found
  for hs: {P.sparse(inb, out, stored) == False{} : Bool}
  for hu: {P.uncovered(sout, out) == True{} : Bool}
  {M.r3.ok(P.Batch.spec(P.Step.bt(P.plan(t, P.PSt{b, beg, k, probe, r0}, P.Seen{True{}, inb, out, stored, sout}, fd))), P.PSt.probe(P.Step.st(P.plan(t, P.PSt{b, beg, k, probe, r0}, P.Seen{True{}, inb, out, stored, sout}, fd))), b) == True{} : Bool}

# A dense SPEC batch b-2 that speculation covered resets the backoff.
law plan_reset:
  for t: Nat
  for b: Nat
  for beg: Nat
  for k: Nat
  for probe: Nat
  for r0: Nat
  for inb: Nat
  for out: Nat
  for stored: Nat
  for sout: Nat
  for fd: P.Found
  for hs: {P.sparse(inb, out, stored) == False{} : Bool}
  for hu: {P.uncovered(sout, out) == False{} : Bool}
  {P.PSt.k(P.Step.st(P.plan(t, P.PSt{b, beg, k, probe, r0}, P.Seen{True{}, inb, out, stored, sout}, fd))) == 0n : Nat}

# Views: whenever a view ends (avail bytes arrived of size, all of them at
# eof), it ends at min(x, size), so a decode sees the same bytes however
# the input arrives.
law plan_view:
  for x: Nat
  for avail: Nat
  for size: Nat
  for eof: Bool
  for v: Nat
  for ha: {Nat.is_le(avail, size) == True{} : Bool}
  for he: {Bool.or(Bool.not(eof), Nat.is_eq(avail, size)) == True{} : Bool}
  for hv: {P.view.at(x, avail, eof) == Some{v} : Maybe<&2, Nat>}
  {v == Nat.min(x, size) : Nat}

# The batch loop reaches the input's end within its fuel (lemma E for the
# planner's fold), for any statistics.
law plan_done:
  for t: Nat
  for size: Nat
  for obs: List<&2, P.Seen>
  for fnd: List<&2, P.Found>
  {P.Pl.ok(P.plans(t, size, obs, fnd)) == True{} : Bool}

# Resolve (lemma D): the lanes of the words of ty from j, holding ys,
# resolved against a window packed in the words of tw that holds wl (at
# most 32768 bytes), write rmap(wl, ys) into the sink, as put_all does.
law resolve_lanes:
  for ys: List<&2, U32>
  for tw: Arr.D.BT
  for ty: Arr.D.BT
  for wl: List<&2, U32>
  for hl: {Nat.is_le(List.length(&2, U32, wl), U32.to_nat(32768)) == True{} : Bool}
  for hwk: {M.wok(U32.to_nat(32768), tw, wl, 0) == True{} : Bool}
  for out: Words.Sink
  for j: U32
  for h: {M.holds16(ys, ty, j) == True{} : Bool}
  {R.rmap_go(List.length(&2, U32, ys), R.Rs{Arr.AR.toArr(tw), Arr.AR.toArr(ty), out}, j) == R.Rs{Arr.AR.toArr(tw), Arr.AR.toArr(ty), R.put_all(X.rmap(wl, ys), out)} : R.Rs}

# The parallel decoder (par/, PAR-PLAN.md 1 and 12), over par/drive.bend's
# Drive: the trusted driver loop as a relation.

# On a valid gzip file z (out: its bytes), for any target tout and any
# regions a batch k, every drive from the decoder's start that did not fail
# wrote exactly out and ended at RDone; one that failed wrote a prefix of out.
law par_complete:
  for z: List<&2, U32>
  for out: List<&2, U32>
  for v: G.Gzip<z, out>
  for isb: {S.is_bytes(z) == True{} : Bool}
  for okz: {BL.large(z) == True{} : Bool}
  for ok: {BL.large(out) == True{} : Bool}
  for hz: {Nat.is_lt(Nat.mul(8n, Pk.lenn(z)), Arr.AR.P2(32n)) == True{} : Bool}
  for tout: U32
  for k: U32
  for got: List<&2, U32>
  for e: Dv.End
  for d: Dv.Drive<z, Dv.begin(z, tout, k), got, e>
  Dv.Right<out, got, e>

# On a valid gzip file, the decoder ends: some drive from its start ends
# without a failure (a driver that answers its reads cannot make it stop).
law par_ends:
  for z: List<&2, U32>
  for out: List<&2, U32>
  for v: G.Gzip<z, out>
  for isb: {S.is_bytes(z) == True{} : Bool}
  for okz: {BL.large(z) == True{} : Bool}
  for ok: {BL.large(out) == True{} : Bool}
  for hz: {Nat.is_lt(Nat.mul(8n, Pk.lenn(z)), Arr.AR.P2(32n)) == True{} : Bool}
  for tout: U32
  for k: U32
  Dv.Ends<z, Dv.begin(z, tout, k)>
