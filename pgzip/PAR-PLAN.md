# Parallel gzip decoding in Bend: plan

The goal is general parallel decoding of any gzip input, with the
same output and verdict as the sequential decoder, proved. The design is
the C prototype's (xpar1, then xpar2's hardening): a deterministic plan,
speculative decoding of regions after a 16-bit marker window, a sequential
chain that accepts or redoes each region, and a parallel resolve. The
proof follows xpar1's plan (b):

> **par_inflate_eq:** for every z, `par_inflate(z) = seq_inflate(z)`: the
> same output, and the same verdict (ok or damaged).

Through the existing `complete_large` / `window_complete` (deflate) and
gzip-frame's `verified` / `rejected`, this gives SPEC conformance for the
parallel decoder **with no LAWS.bend change** in deflate, gzip-frame or
tar. `run_extract(bytes, gz, w)` keeps its signature: there is no thread
count and no chunk size parameter, because the plan depends only on the
input bytes and a budget constant.

This directory, `pgzip/`, holds the spec-level part, proved now:
`LAWS.bend` (25 laws), `PROOF.bend`, `specx.bend` (definitions) and
`proof/`. Nothing here changes deflate, window.bend, gzip-frame or crc32.

Status (2026-12-16, xpb 6): the planner (`plan.bend`, §1.2) and the resolve step
on arrays (`resolve.bend`, lemma D) are written and proved: 13 more laws
in `LAWS.bend` (38 in all, the 25 spec-level ones unchanged), checked
with the stock checker, no TRUST, in 8 s on the cluster. Lemma E is
proved for the planner's batch loop; F is skipped for the sequential CRC
(§3). Lemmas A, A′ and A16's paired decoder are proved (§3), and so are A16's
list-level step and B (xpb 4); of C, the restart (REST) and the accept
step (ACCS), the member boundary (MSTART) and one step of the chain's
reader (CST) are proved (xpb 5, 6).

**The parallel decoder runs, and is not proved.** `find.bend`,
`chain.bend` and `resw.bend` are a working program (§6 has its identity
checks and times), but `par_inflate_eq` is open: what is missing is the
rest of C's induction (§3, C, "The chain as built"), and G. Nothing
outside pgzip/ uses the program, and nothing should until then.

## 1. Architecture

### 1.1 Data flow

```
input bytes (whole, or reader.bend's sliding window with absolute offsets)
  │
  ├─ plan(b)    pure: statistics of batch b-2 + finds of batch b-1 + budget
  │               → cs(b), mode(b) ∈ {SPEC, SEQ}, region keys, caps, views
  ├─ find       par_map over batch b+1's regions: first resume key
  ├─ spec16     par_map over batch b's SPEC regions: decode from the key
  │               after marks(32768), 16-bit lanes, up to the next key
  ├─ chain      sequential fold over batch b: accept / redo / resume
  ├─ resolve    parallel tree: rmap(window_i, piece_i), per-piece CRC
  └─ emit       reader.bend's RFull loop (tar's consumer), CRC/ISIZE per
                member
```

The fold over batches carries `(p, window, chunk-start window, statistics
of the last two batches, backoff k)`. One step is
`par_map(find)(b+1)` ∥ `par_map(spec16)(b)`, then `chain(b)`. Two batches
in flight is the pair `(chain(b), specs(b+1))`.

### 1.2 The planner (pure)

All rules are integer comparisons on statistics the chain already has.
They come from xpar2 and are checked there by trace diffs: the plan is the
same for every thread count, for forced speculation at t1/t0, and for
stdin.

- **Batches.** N = 8 regions of `cs(b)` bytes. Batch b starts where batch
  b-1 ends.
- **Chunk size.** `cs(b) = clamp(round_down_64K(tout / r(b)), 64 KiB, 1 MiB)`.
  - `r(b)` is batch b-2's out/in ratio, x16 fixed point, prior 4:1 for
    b < 2.
  - `tout = cap / 3`.
- **Mode.** Batch b is SEQ when any of these holds, else SPEC:
  1. `(in - stored) * 12 < out` in batch b-2: low compute density.
  2. Fewer than 1/4 of batch b-1's regions found a key.
  3. Batch b-2 was SPEC and less than half of its output came from
     accepted speculation.
  4. Backoff: each failure of rule 2 or 3 moves the next SPEC attempt to
     b + 2^k (k counts consecutive failures; the step is capped at 64 batches). A SPEC batch that
     covers resets k.
- **Budget.** `2·N·cap + 3·known + input window + scratch ≤ B`, with
  `cap = (B - fixed) / (2N)` and at least 1 MiB. B is a program constant
  (96 MiB).
  - In Bend a batch's speculative results are all live until the chain
    consumes them, so the rule above is exactly the worst case for P = 1.
- **Per-chunk pause.** 16-bit output above 24× its input, after at least
  256 K elements: the chunk stops and the chain continues sequentially.
- **Views.** A decode reads only a fixed prefix of the input:
  - a speculative chunk up to `stop + 512 KiB`;
  - a known-window segment up to `start + 2·known_cap + 512 KiB`;
  - a trial up to `region end + 512 KiB`.

  At the view end the inflater pauses at a symbol or block boundary. A
  pause is never an error.
- **t ≤ 1.** All batches are SEQ. This is scheduling only: the same bytes
  either way, by par_inflate_eq.

The planner and the finder never enter the proof. They choose which work
is done, and the chain re-verifies everything (§3, lemma C).

**Implemented** in `plan.bend` (imports Base only), proved in
`proof/plan.bend`, laws `plan_*`:
- `plans(t16, size, obs, fnd)` folds `plan` over the batches. Its inputs
  are the input size, batch b-2's statistics (`obs`: `Seen{spec, in, out,
  stored, sout}` or `NoSeen`) and batch b-1's finds (`fnd`: `Found{n,
  found}`), nothing else: there is no thread count to depend on.
  `t16 = 16 tout` (`T16()`) is a parameter only so that proofs keep it
  symbolic (the stock checker would unfold it as a unary Nat).
- A batch is `Batch{b, spec, beg, units, r16}`: 8 regions of `units`
  64 KiB units, `cs = units · 64 KiB`, `units = clamp(t16 / r16 / 64K, 1,
  16)`. The budget constants are U32 (`BUDGET` 96 MiB, `CAP = (B -
  FIXED) / 16`, `TOUT = CAP / 3`); `plan_budget` checks `16 cap + fixed ≤
  B` and `cap ≥ 1 MiB`.
- Rules 1–4 as above; the backoff state is `(k, probe)`: the next SPEC
  attempt is not before batch `probe`, and a failure sets `k = min(k + 1,
  6)`, `probe = b + 2^k`.
- Proved: `plan_units` (1 to 16 units), `plan_tiles` (batch b starts at
  beg, the next state is batch b + 1 at its end), `plan_moves`,
  `plan_backoff` (k ≤ 6), `plan_probe` (the probe stays or moves at most
  64 batches ahead), `plan_spec_find` (rule 2), `plan_spec_seen` (rules 1
  and 4), `plan_rule3`, `plan_reset`, `plan_view` (a view ends at
  `min(x, size)` however the input arrives) and `plan_done` (the fold
  reaches `size` within its fuel).
- `tests/plan.bend`: a scripted 40 MiB run against a hand-worked plan
  (compiled, `bend -o`).

### 1.3 Finder

xpar1's candidate filter with xpar2's word-parallel scan: one 64-bit load
gives the candidate mask for 32 bit offsets, using plain U32/U64 bit
operations. It scans at most the region's first 128 KiB.

A trial decode confirms a candidate. The xpar2 rules apply: a full trial
buffer counts only after a dynamic header or inside a member's first
block, and a stored start needs a second stored header at LEN + 4. The
finder's result is a key (a bit position) or none. Its soundness is not
needed (§3).

### 1.4 Speculative 16-bit decode (spec16)

The decoder starts at a key with history `marks(32768)`, that is
`[256, 257, …, 33023]`: element 256 + i stands for byte i of the unknown
window. It decodes blocks with output elements below 2^16, two lanes per
U32 word (Bend arrays are U32, so a 16-bit lane array halves the memory of
one word per element).

The cheapest way to get it is to make window.bend's block loop generic
over the lane width (8 or 16) with the same control flow: one
completeness lemma, instantiated twice. Duplicating the loop is the
fallback. At a block end with no marker in the last 32 KiB it switches to
byte lanes. The output is a run of blocks (`X.Run`), ending at the first
resume key at or past `stop`, at the cap, or at the view end (a pause).

**P = 1 pieces first.** A speculative segment that fills its cap pauses,
and the chain continues sequentially from that point with the real window
(xpar1's behaviour, about 10% slower at t10 with B = 96). Pieces (P > 1:
continue speculatively from the paused state, history = the previous
piece's last 32 KiB in the same marker space) come later. Lemma B already
covers them, because `rmap` composes over a history that is itself
symbolic.

### 1.5 Chain fold

The fold is sequential over the regions of a batch. Its state is the true
position p (a block boundary), the real window W (the last ≤ 32 KiB
bytes), the number v of valid bytes since the member start, and the
member state.

- **Accept.** The region's key equals p, and `allok(256 + 32768 - v, y16)`
  holds. Then the output is `rmap(W, y16)`, p moves to the segment's end
  key, and W becomes the last 32 KiB of `W ++ output`.
- **Redo.** The key differs from p, or there is an invalid marker, a
  pause or a gap. Then the chain runs a known-window segment from p with
  W up to the next stop.
- **Resume.** A paused segment continues from its state with a larger
  view.
- **Member end.** Check CRC/ISIZE as reader.bend does. W becomes [],
  v becomes 0, and the next header is parsed.

### 1.6 Resolve tree and CRC

A parallel tree over the batch's accepted segments computes
`rmap(W_i, y_i)` and the CRC of each piece. Pieces join like parcrc.bend:

- a `Batch{parts, crc, shift}` per leaf;
- `join(l, r) = Batch{ONode{a, b}, mul(n, x) ^ y, mul(m, n)}`;
- the fork is `a b = tree(l) tree(r)`.

The combine is `crc_combine` (§2, law 25), stated with
`crc_shift(n, c)` (n byte steps of zeros). The mul form,
`crc_shift(n, c) = mul(x^(8n) mod P, c)`, is an implementation lemma
(§3, lemma F).

Alternative with no new CRC lemma: CRC the resolved output sequentially
with crc32's `append` law. That is fast enough once the hardware CRC
(fork#82) is in the compiler.

## 2. Spec-level laws (proved: `LAWS.bend`, `PROOF.bend`)

Notation:
- `S` is deflate/SPEC.bend, `G` is gzip-frame/SPEC.bend, `X` is
  `specx.bend`. `++` is `List.append(&2, U32, ·, ·)`.
- `S.Blocks<out, bits, out2, rest>`: SPEC's blocks, from history `out` to
  `out2`, consuming `bits` down to `rest`.
- `X.Run<out, bits, out2, rest>`: a run of non-final blocks (RNil / RCon,
  each RCon a BFINAL = 0 bit and an `S.Block`).
- Result types (all `is Data`, all in specx.bend):
  - `X.Split<out,bits,out2,rest,n> = {mid, b2, r: Run<out,bits,mid,b2>, hn: rlen(r) == n, k: Blocks<mid,b2,out2,rest>}`;
  - `X.Grow<o,o2> = {y, e: o2 == o ++ y}`;
  - `X.WinB<h,o,bits,o2,rest> = {y, k: Blocks<o,bits,y,rest>, e: o2 == h ++ y}`, and `X.WinR` for runs;
  - `X.SubB<w,m,bits,o2,rest> = {m2, k: Blocks<m,bits,m2,rest>, e: rmap(w,m2) == o2}`, and `X.SubR`;
  - `X.MSplit<bytes,out,tail,n> = {o1, r, k1: Members<bytes,o1,r>, hn: mlen(k1) == n, o2, k2: Members<r,o2,tail>, e: out == o1 ++ o2}`;
  - `X.Reset<bytes,h,out> = {n, pad, bl: Blocks<h, bits_of(take(bytes,n)), h ++ out, pad>, hb: is_bytes(out)}`.
- Functions:
  - `rmap(w, xs)` replaces each element x ≥ 256 by `at(w, x - 256)` and
    keeps bytes;
  - `marks(n) = [256, …, 255 + n]`;
  - `ok(lo, x) = x < 256 ∨ lo ≤ x`, and `allok`/`allbad` are "all ok"
    and "none ok";
  - `more(v)` counts the More blocks of v, `rlen` the blocks of a run,
    `mlen` the members.

| # | law | statement (hypotheses ⇒ conclusion) | file (lemma) |
|---|---|---|---|
| 1 | blocks_split | `v: Blocks<out,bits,out2,rest>`, `n ≤ more(v)` ⇒ `Split<out,bits,out2,rest,n>` | run.bend (split) |
| 2 | blocks_join | `Run<out,bits,mid,b2>`, `Blocks<mid,b2,out2,rest>` ⇒ `Blocks<out,bits,out2,rest>` | run.bend (join0) |
| 3 | run_app | `Run<out,bits,mid,b2>`, `Run<mid,b2,out2,rest>` ⇒ `Run<out,bits,out2,rest>` | run.bend (app0) |
| 4 | blocks_ext | `Blocks<o,bits,o2,rest>` ⇒ `Blocks<h++o,bits,h++o2,rest>` | pext.bend (blocks.ext0) |
| 5 | run_ext | the same for Run | pext.bend (run.ext0) |
| 6 | blocks_grow | `Blocks<o,bits,o2,rest>` ⇒ `Grow<o,o2>` | pext.bend (blocks.grow0) |
| 7 | run_grow | the same for Run | pext.bend (run.grow0) |
| 8 | dist_le | `dc < 30`, `Bits<dist_extra(dc),b3,f,b4>` ⇒ `distance(dc,f) ≤ 32768` | dist.bend (dist.le) |
| 9 | blocks_window | `Blocks<h++o,bits,o2,rest>`, `32768 ≤ |o|` ⇒ `WinB<h,o,bits,o2,rest>` | win.bend (blocks.win0) |
| 10 | run_window | the same for Run | win.bend (run.win0) |
| 11 | blocks_subst | `Blocks<m,bits,m2,rest>` ⇒ `Blocks<rmap(w,m),bits,rmap(w,m2),rest>` | subst.bend (blocks.mk0) |
| 12 | run_subst | the same for Run | subst.bend (run.mk0) |
| 13 | blocks_unsubst | `rmap(w,m) == o`, `Blocks<o,bits,o2,rest>` ⇒ `SubB<w,m,bits,o2,rest>` | subst.bend (blocks.sb) |
| 14 | run_unsubst | the same for Run | subst.bend (run.sb) |
| 15 | marks_resolve | `|w| == n`, `n ≤ 32768` ⇒ `rmap(w, marks(n)) == w` | valid.bend (marks.res) |
| 16 | blocks_valid | `allok(lo,o)`, `Blocks<o,bits,o2,rest>` ⇒ `allok(lo,o2)` | valid.bend (blocks.ok) |
| 17 | run_valid | the same for Run | valid.bend (run.ok) |
| 18 | blocks_back | `Blocks<h++o,bits,o2,rest>`, `allbad(lo,h)`, `o2 == h++z`, `allok(lo,z)` ⇒ `WinB<h,o,bits,o2,rest>` | back.bend (blocks.back0) |
| 19 | run_back | the same for Run | back.bend (run.back0) |
| 20 | blocks_bytes | `is_bytes(o)`, `Blocks<o,bits,o2,rest>` ⇒ `is_bytes(o2)` | valid.bend (blocks.ib) |
| 21 | member_reset | `S.Inflate<bytes,out,tail>`, any h ⇒ `Reset<bytes,h,out>` | mem.bend (reset) |
| 22 | members_split | `k: Members<b,out,t>`, `n ≤ mlen(k)` ⇒ `MSplit<b,out,t,n>` | mem.bend (split) |
| 23 | members_join | `Members<b,o1,r>`, `Members<r,o2,t>` ⇒ `Members<b,o1++o2,t>` | mem.bend (join0) |
| 24 | gzip_members | `G.Gzip<b,out>` ⇒ `Members<b,out,[]>` | mem.bend (gzip.members0) |
| 25 | crc_combine | `Crc32.list(p, xs++ys) == crc_shift(|ys|, Crc32.list(p,xs)) ^ Crc32.list(0,ys)` | crcc.bend (COMB) |

How the requested lemmas map onto the laws:

- **Blocks split at non-final boundaries:** laws 1–3.
- **Prefix extension:** laws 4–5, with the converse in 9–10 (through
  8: every SPEC distance is at most 32768, so a 32 KiB window
  suffices) and monotonicity in 6–7.
- **History replacement:** laws 11–14 (substitution commutes with SPEC
  decoding, both directions) and 15 (the marker window resolves to the
  window).
- **Invalid marker ⇔ out-of-range reference:** two directions.
  - Law 16, the forward direction: from a history whose markers are all
    ≥ lo, the output's are too. So an invalid marker (< lo) in the
    symbolic output must come from a reference beyond the v valid bytes.
  - Law 18, the converse: if the output after J is all ok, then no
    reference reaches into J, so the decode is one after the real bytes
    alone. Its key step is that every SPEC length is at least 1
    (lenc.bend): a reference that reaches into J copies an element of J
    first, and that element stays in the output.
- **Member resets:** laws 20–24. A member decodes the same after any
  history and writes only bytes (no marker survives a member start), and
  the members of a gzip file split and join at every member boundary.
- **CRC combine:** law 25. parcrc.bend is unproved (`enabled() = False`,
  tar-demo only), so this is a fresh proof over crc32's register: the step
  is linear over GF(2) (crcl's BITS), and `list_go` is linear in its
  register (crcc's LGL).

Building blocks used from existing proofs:

- deflate/SPEC.bend definitions only (types, copy, at, distance, the
  tables). No deflate proof file is imported: cs1 and cs4 import
  deflate.bend, which xport 1 is changing, so dist.bend re-proves the
  small facts it needs (lsb value, power-of-two bounds).
- proof-kit: array.bend (BP.and.*, BP.U.add/sub/le, AR.P2, C1 clashes,
  C4.Nat.add_zero, V.Lt.no0) and nat.bend (lt.rw, lt0.no, nlt.le,
  succ.gen).
- crc32/proof/crcl.bend (BITS, w.xp, u.xa, wcons) and crcp.bend (APP:
  list over an append).
- gzip-frame/SPEC.bend (Member, Members, Gzip) definitions only.

Check cost (stock bend2 checker, origin/main 4b23f675, no TRUST):

- cluster: `bun tools/rchk.ts pgzip/PROOF.bend`, ALL PROOFS CHECK in 8 s,
  all imports included;
- locally, per file: lst 0.2 s, run 0.2, sz 0.1, pext 0.2, dist 0.5,
  win 0.6, subst 0.2, valid 0.4, lenc 0.5, back 0.6, mem 0.4, crcc 3.0.

There are no @unsafe, axioms or holes.

`--verdict` gives ALL PROOFS CHECK on back, mem and subst. On anything
that imports crc32/proof/crca.bend (crcc, and so PROOF.bend) it stops at
crca's EXP0 with "out of fuel". That is pre-existing: crc32/proof/crcp.bend
alone stops the same way.

## 3. Implementation-phase lemmas

These are stated on the decoder (window.bend with the rich Huffman
tables, 1df7705). They are internal lemmas, not laws. Checked with the
stock checker, no TRUST: `pgzip/PROOF.bend` imports them (45 s on the
cluster on eb39a32, with A, A′, A16's pairing and PL).

G needs completeness only: gzip-frame's `Damaged` covers missing bytes,
stray bytes, header and CRC/ISIZE errors, not corrupt DEFLATE data. A
damaged file is rejected by the same frame parsing plus the CRC check of
the parallel output, and any anomaly in the parallel path falls back to
the sequential decoder, so no decoder-soundness lemma is needed.

- **A. Resumable completeness** (window.bend). The
  window inflater, started at a block-boundary key with any history H
  (bytes, or symbolic for spec16), computes the y of the
  `X.Run<H, bits, H ++ y, rest>` derivation. It stops at the first resume
  key ≥ stop, at the cap, or at the view end. Conversely, failure means
  no derivation.
  - This restates window_complete's internal invariant: state = (bit
    position, window, block state).
  - Instantiations:
    - H = W: known-window segments and redo;
    - H = marks(32768): spec16;
    - H = []: member start.
  - **Done** (`seg.bend`, `proof/seg.bend`, `proof/aseg.bend`).
    - `seg(fuel, z, lim, eof, stop)` runs window.bend's slices. Before
      each block header (not after the final block) it stops if the
      reader's bit position `8 bp - cnt` is ≥ stop, leaving
      `PFull{PHead{}}`, a state no slice makes. `start_at(a, b, j, n, out,
      pos)` starts at bit j of byte b with history out.
    - `proof/seg.bend`'s `SEG` (generated by `gen_seg.py` from wstep's
      RUN): from any state with wstep's invariant `INV`, seg keeps it and
      ends at the stream's end, at a boundary at or past stop, full, or
      short of input (`RQS`).
    - `proof/aseg.bend`'s `ASPEC`: from `S.Blocks<H, bits, out2, rest>`
      at bit j of byte b of the input view, with the output window
      holding H's last bytes, `seg(wfuel(n, lim), start_at(...))` ends
      with `INV` for those blocks (`AM`: the same from cs11's model).
      `INV` needs no byte history: `packr` keeps each element's low byte,
      so H may be markers.
    - `tests/seg_test.bend` (compiled): a stream decoded as segments of
      30000 input bytes, each from where the last stopped with the last
      32 KiB as history, equals the input (zlib levels 0/1/6/9 and
      Z_FIXED, text and text + random).
- **A16. Lane variant.** Markers do not fit in a byte. Instead of 16-bit
  lanes, each element is two bytes in two output arrays (planes), decoded
  after two byte histories H1, H2 that hold the markers' planes.
  - **Done** (`pair.bend`, `proof/pair.bend`). `seg2` decodes once and
    writes both planes, so the Huffman work is not doubled. `SEG1`/`SEG2`:
    each plane of `seg2` is exactly `seg` after that plane's history (the
    writes never decide what is read), so lemma A covers both. Each step
    lemma is stated for any motive and takes its hypothesis as a
    function, because arrays are linear.
  - The encoding (`planes.bend`, `proof/planes.bend`): marker 256 + k
    with k = 256 q + r is (r, 128 + q) if r < 128, else (r, q). `PL`: for
    k < N (N = 128 * 256, a parameter) the two planes differ and `pidx`
    gives k back, so equal planes are a literal byte.
  - **Done** (list level, `proof/plst.bend`, definitions `plane1`/`plane2`,
    `res2`, `rmap2` in specx.bend). `PLANES`: a run after `marks(N)` to m2
    is a run after each plane Pi = `planei(marks_go(N, 0))` to
    `rmap(Pi, m2)` (`RUNW`, laws 12 and 15), and `rmap2(w, rmap(P1, m2),
    rmap(P2, m2)) = rmap(w, m2)` for any w of N bytes (`RES2`): a byte has
    equal planes, a marker different ones whose `pidx` is its index (PL),
    and a marker past N is 0 in both planes and in w. N = 32768 is a
    parameter with `hN: Nat.mul(128n, 256n) == N`, given by `M128()` (a
    chain of literal additions: the checker unfolds the product as a
    unary Nat).
- **A′. View pause.** A pause at the view end is a
  symbol or block boundary, and resuming with a larger view gives the
  same result as decoding with the larger view from the start.
  - **Done** (`seg.bend`'s `reseat`, `proof/aview.bend`'s `AVIEW`, from
    wfill's `INV.F`). A state paused short of input, moved to any larger
    view of the same input that still holds the reader, keeps `INV` for
    the same blocks and runs on as lemma A's segment.
- **B. Accept step** (needs A). Suppose:
  - spec16 at key p gives y16 with `Run<marks(32768), bits, marks ++ y16, rest>`;
  - the real window W has v ≤ 32768 valid bytes;
  - `allok(256 + 32768 - v, y16)` holds.

  Then the real decode from p is `rmap(W', y16)`. Here W' is W padded to
  32768 on the left with markers that no reference reaches. The proof:
  - law 12 (run_subst) gives a decode after `rmap(W', marks) = W'`
    (law 15) to `W' ++ rmap(W', y16)`;
  - law 17 / 19 (run_valid, run_back) drop the unreached part of W', or
    law 10 (run_window) when v = 32768;
  - for a non-ok y16, law 16 plus A show that the sequential decode also
    fails, which is par_inflate_eq's error case.
  - **Done, on the decoder's model** (`proof/accept.bend`, `ACCEPT`). The
    chain's state at a block boundary is cs11's `BsTy` (the blocks fs
    left, well formed after the true history H = A ++ W, writing out2),
    which lemma A's `AM` consumes; no SPEC derivation is needed past the
    member start. `SEMR`: `sem(fs, rmap(w, h)) = rmap(w, sem(fs, h))`
    (literals and stored bytes are bytes, copies move elements). `WFL`:
    well-formedness after any history of at least 32768 elements (every
    distance is at most 32768, wloc's `tkC.q`). `ACCEPT`: with W of N =
    32768 elements (padded at a member start), fs is well formed after
    each plane Pi and writes `rmap(Pi, Y)` after it, and out2 is
    `rmap(W, Y)` then A, for the one marker-level output `Y = sem(fs,
    marks(N))`; plst's `RES2` resolves the planes to `rmap(W, Y)`.
    `allok` is not needed for completeness: a true derivation never
    reaches past the member start.
- **C. Chain induction** (needs A, B). The chain's p is always a true
  block boundary, with the real window and member state.
  - Accept: lemma B, then p moves to the end key, a boundary by law 1.
  - Redo: lemma A with H = W.
  - Pause: lemma A′.
  - Speculative work at keys other than p is never used, so finder
    soundness is not needed.
  - Laws 2–3 rebuild the member's `S.Blocks` from the accepted runs, and
    laws 21–24 cover member boundaries.
  - **Design after xpb 4** (not yet proved). The chain works on the
    decoder's model, not on SPEC derivations: its state at the true
    boundary key p is `AM`'s precondition (Qb, Jb, bits with `hz`, and
    cs11's `BsTy` facts fs/ps after the true history). Two obstacles
    shaped it:
    - The model at a stop is a witness of `SEG` (wstep's STEP returns an
      existential state), so nothing says it is a suffix of the start's
      fs, and two runs (two planes, or a plane and the true run) give
      unrelated models. Equal encodings do not give equal blocks (a
      suffix of a DEFLATE bit string can parse as other blocks: the
      finder's false positives). So the proof never compares models.
    - The reader at a stop holds up to 32 bits in `buf`; INV.V only says
      `bitsn(C, buf) ++ bytes from P` is the model's bits, not that buf
      came from the input. A restart (start_at at the key) needs that.
      Fix in the program, not the proof: before restarting, check at run
      time that buf's C bits are the input's bits at [8P - C, 8P)
      (cheap); if not, continue the stopped state sequentially. A failed
      check costs speed only, never correctness, so its completeness is
      never needed.
  - Steps, each at a block boundary key p where the true state stopped:
    - **REST** (restart): INV at a stop at a block head (SH, last False:
      fs non-empty by PX) and the buffer check give AM's precondition at
      p for history `lapp(os2, G)`: `hz` from VW, wfg/sem from GI, the
      padding offset from the r8 alignment. Then a true segment from p
      is `AM` (lemma A) again.
      - **Done** (`chk.bend`, `proof/chk.bend`, `proof/rest.bend`),
        simpler than planned: only the reader changes, so no SPEC bits or
        model are rebuilt. `rd_check` rebuilds start_at's reader at the
        key (byte b, bit j of q = 8 pos - cnt), refills it a byte at a
        time (D.bf_step) while below cnt bits, at most 24 and inside the
        window, and compares pos/buf/cnt with the stopped reader. `CHK`:
        a passed check means both readers have the same view (reader.bend's
        VW, by VW.step per byte). `REST`: INV at the stopped SH snapshot
        gives INV at `SH{r0(key), o, fs, ps, False}`, the same model,
        history, output F and tail T. `RSEG`: then start_at + seg from the
        key ends in `RQS` as lemma A does. Mutants (no buf comparison, no
        24-bit bound) are rejected.
    - **Accept**: the planes start with start_at at p (key = p) after
      P1, P2. `ACCEPT` (restated for a history `lapp(w, g)`, w the 32768
      window, g older) and AM give RQS for each plane. The true restart
      from p (not run) gives RQS too, and seg2 started beside it
      (`seg2(W, P1)`, SEG1/SEG2) shows its reader/pos/phase are the
      planes'. Each run's output os2 ++ G is the suffix of its final
      output F of the same length (msem only prepends: a Grow lemma, to
      write), so os2_i = rmap(Pi, Ys) and os2_T = rmap(W, Ys) for one
      marker suffix Ys of Y; RES2 gives `rmap2(W, os2_1, os2_2) = os2_T`.
      The program's state after an accepted region is the planes'
      reader with the resolved window, equal to the true run's state,
      so the chain goes on from the true run's INV (then REST again).
      - **Done so far** (`proof/sfx.bend`, `proof/pinv.bend`, `acc.bend`,
        `proof/accr.bend`): `SUF` (a window whose `++ g` is a suffix of
        `M ++ g` is M's last |os2|) and `ACC3` (the three windows are
        rmap(W/P1/P2, one suffix of Y) and `rmap2(W, os1, os2) = osT`);
        `PINV1/2` + `PF1/2` + `TF` (from the true INV at a restart with
        `os = onto(W, [])`, each plane's run has INV for the same model
        with history `onto(Pi, [])`, G = [], output `rmap(Pi, Y)`; the
        true output is `rmap(W, Y) ++ G`); `acc_res` (code: the planes'
        reader, the two byte planes resolved through the packed window
        into a fresh array) with `ACCR` (its window array packs
        `rmap2(W, os1, os2)` when the planes are bytes, |W| = 32768).
        Mutants (pidx swapped, put byte + 1) are rejected.
        `proof/pbytes.bend`: plane 1 of anything and plane 2 of the 32768
        markers are bytes, rmap through bytes is bytes, and so is every
        window in ACC3's suffix form. `proof/accw.bend`'s `ACCW`: with
        ACC3's hypotheses, `acc_res(Wz2{br, packr(os1), packr(os2), pos,
        ph, last}, packr(W)) = Wz{br, packr(osT), pos, ph, last}` (the
        state equation of the accept step; `U32.to_nat(32768) = N` comes
        from `mulfit(128, 256)`, never by evaluation). `proof/pharr.bend`
        (`PHA1/PHA2`): the plane histories the chain builds (acc.bend's
        `ph_arr(ph1/ph2(N, 0))`) pack `onto(plane_i(marks_go(N, 0)), [])`,
        PINV's histories.
        `SEGS` (proof/rest.bend, RSEG now calls it): INV at a restart
        snapshot `SH{r0(b, j), o, fs, ps, False}` with b inside the
        window ⇒ RQS of `seg(start_at(win, b, j, n, packr(os), pos))`,
        for any history: apply it to REST's INV (true run) and to
        PINV1/PINV2 of REST's INV (the planes, histories onto(Pi, [])).
      - **Done: the assembly** (`acc.bend`'s `acc_seg`, `proof/accs.bend`'s
        `ACCS`). At a restart snapshot `SH{r0(b, j), o, fs, ps, False}`
        whose INV has the true window as the output window (`os =
        onto(W, [])`, |W| = 32768 bytes, G older), the program's state
        `acc_res(acc_seg(fuel, win, b, j, n, packr(onto(P1)),
        packr(onto(P2)), pos, ..), packr(W))` is the true segment's
        `seg(fuel, start_at(.., packr(onto(W)), pos), ..)` (never run),
        with its `RQS` for the true INV's F, G, T. The proof device is a
        third paired run `XT = seg2(beside(true start, plane-1 history))`:
        `SEG1`/`SEG2` (with `PB1`, `STB`: start_at passes the output array
        along) give p1(XT) = true run and p2(XT) = plane-1 run = p1(X12),
        so `COMB` (on erased field variables: a linear state may appear
        once per side of an equation) gives `X12 = Wz2{true br, packr(os1),
        packr(os2), true pos, ph, last}` and equal positions. `SEGS` on the
        restart INV and on `PINV1/PINV2` of it gives the three RQS, `TOC`
        keeps what the step uses (`RQC`: state, `pos = |os2|`, the lim
        bound, wdi's `FSFX`), `TF`/`PF1`/`PF2` turn the suffix facts into
        ACC3's equations, and `ACCW` closes (`CORE`). SEGS's hypotheses
        travel as one value `ENV` (the stock checker overflows its stack
        on a def with all of them, the accept step's and an INV as
        separate parameters). A mutant (planes swapped in acc_seg) does
        not check (the checker overflows its stack on it: no clean type
        error, so weak evidence).
    - Redo / pause: the true segment from p (REST, then SEG), A′ for a
      pause.
    - **Member boundary. Done** (`proof/mstart.bend`, `MSTART`),
      simpler than planned: a member's derivation starts from the empty
      history, and law 4 puts *any* history in front of it, so the chain
      keeps its window W across a member boundary (no zero padding, no
      `sem.ext`/`wfc.mono`). From `S.Inflate` of the bytes left at byte b
      of the input window, start_at's snapshot at (b, bit 0) with
      `onto(W, [])` as the output window has the restart INV (the form
      ACCS, SEGS and REST take) with F = W ++ out, G = [], and T = the
      last byte's pad bits, the bytes after the stream, 16 zero bytes.
      A mutant (the output put before W) does not check (a stack overflow
      again, not a type error).
    - **The chain as built** (`chain.bend`): gzip-frame's reader over the
      whole input (I = 0, eof = True), so headers, trailers, CRC and
      counts keep their proofs, with two more moves in a member's data:
      decode to a stop (`seg_mem`) and take a region over (`accept`). Its
      window is cut to the last 32 KiB at each step (`rebase`). Regions
      are resolved together through *guessed* windows, and one is taken
      over only if the chain is live at its key and its own window equals
      the guess, word by word; so nothing is to be proved of the finder,
      of the guesses or of the plan.

      Invariant CI of `Ch{rd, em, outs}`: for some G and m, gs4's
      `RI(rd, G, out, m)`, the status not RFull, the bytes put out are
      out's first |G| + em, and em = 0 with G = [] or em = 32768.
      1. **Done: a member's step** (`proof/segm.bend`, `SMN`): mem_new of
         any snapshot with INV that is at the stream's end, full, or at
         the stop, made live (`alive`), has RI; the measure fell, or it
         stands and the window is full or the stop is met.
      2. **Done: the chain's step** (`proof/chstep.bend`, `STJ`: SEG then
         SMN; `proof/chstep2.bend`, `CST`): `stepj` at every place keeps
         RI, is never RFull, and while live goes on as in 1 (gs0's STEP
         outside a member's data). Static facts travel as accs's `ENV`.
         Mutants of chain.bend: a full stop not resumed is a type error;
         crc and count swapped in the trailer step overflows the
         checker's stack (no clean error).
      3. Open: `rebase`. lw_loop builds `packr(e, tk(32768, os))` (needs
         "a word set at 4i is four put_bytes", also used by 6); RI moves
         to G' = dp(32768, os) ++ G at all five places (gd6's `OSLX` for
         INV, gq3's `SH.*`/`SD.*` as the pattern); the chunk put out is
         out's slice from |G| + em (gd6's `WOKG`).
      4. Open: fuel. 2 ((|out| - put out) + m) + (1 if pos <= 32768) falls
         at every turn of `adv`, and `output_bound` (|out| <= 32768 |z|)
         gives 65538 size + 8, what the driver passes.
      5. Open: moving a region's INV (view I, N, eof False, xb 8) to the
         whole input (I = 0, eof True, xb 8n) by shifting each snapshot's
         reader; then ACCS at xb = 8 and SMN with w = True give RI after
         `accept`. The keys are U32: 8 |z| < 2^32 is needed.
      6. Open: `res_w` = `acc_res` (tests/resw.bend tests it), and
         the window comparison: 8192 equal words of two depth-13 arrays
         make them equal.
      7. Open: every region in `found`/`ja_loop`/`jt_tree`/`res_tree` is
         spec's of some view and key; then rounds and batches, for any
         list of such regions.
- **D. Resolve.** The tree computes `rmap(W_i, y_i)` per segment. This is
  a functional fact about `rmap` on arrays (`rmap.app`, `rmap.at` in
  subst.bend are the list versions).
  - **Done** (law `resolve_lanes`, `resolve.bend`, `proof/resolve.bend`,
    model `specm.bend`). `rmap_go(n, Rs{w, y, out}, j)` reads the n
    16-bit lanes of y from j (two to a word) and writes what each stands
    for into a byte sink: a byte stays, `256 + k` becomes byte k of the
    window packed four to a word in w (byte-words' `byte_at`), 0 past
    32768. If y's words hold the list ys from j (`holds16`) and w's hold
    the window wl, `|wl| ≤ 32768` (`wok`: one Bool over the 32768 bytes,
    kept as `wok(U32.to_nat(32768), …)` with no wrapper, because the stock
    checker unfolds a wrapper's 32768 steps), then the sink gets
    `put_all(rmap(wl, ys))`, specx.bend's rmap. Arrays are proof-kit
    mirror trees (`AR.toArr`; gget.bend's TOFS: every array is one).
  - `tests/resolve.bend` (compiled): markers into the window, past it, and
    the last marker, against `put_all(rmap)`.
  - Left for the tree: the per-segment fork/join (parcrc style) is code
    only; each leaf is `resolve_lanes`.
- **E. Termination / extract_done.** Speculative fuel is bounded by the
  region plus cap, the finder and trials by the region, and the fallback
  is the sequential decoder with its fuel argument. The statement is
  unchanged.
  - **Done for the batch loop:** `plan_moves` (each batch moves forward)
    and `plan_done` (`plans` reaches the input's end with fuel `size + 1`,
    for any statistics). The fuel of spec16, the finder and the chain is
    stated with those functions, after xport 1.
- **F. CRC fast combine.** `crc_shift(n, c) = mul(xpow(8n), c)` for
  parcrc's `mul` (GF(2)[x] mod P), then `join` = law 25. Optional: the
  sequential `Crc32.append` path needs nothing.
  - **Skipped:** the first version CRCs the resolved output sequentially
    with crc32's `append` law (fast with the hardware CRC of fork#82), so
    G needs no F. F stays the way to a parallel CRC tree later.
- **G. par_inflate_eq** (needs C, D, E, F or the sequential CRC):
  `par_inflate(z) = seq_inflate(z)`, output and verdict.
  - Scope of the route in C: the reader's invariant gives, for a gzip file
    `z` of `out`, that the chain ends done with out, and for SPEC's damaged
    inputs that it does not end done. That is what the existing laws
    state. Equality with the sequential reader on *arbitrary* corrupt
    input (the same prefix and the same status) does not follow from it;
    it is only tested (§6). Then tar's
  `tar_real` / `tar_entries` / `tar_cli` / `tar_gz_bad` and gzip-frame's
  `verified` / `rejected` are re-proved for the new extraction function
  with unchanged statements.

What does not wait for xport 1:

- the planner (done), the finder and the resolve tree as code;
- lemma D on arrays (done);
- lemma F (skipped for the sequential CRC).

None of these touch deflate.bend or window.bend.

## 4. File layout

```
pgzip/                       new lib (own BendHub package later)
  PAR-PLAN.md                this plan
  specx.bend                 definitions: Run, Split, Grow, WinB/WinR,
                             res/rmap, SubB/SubR, marks, ok/allok/allbad,
                             mlen, MSplit, Reset, crc_shift
  LAWS.bend                  the 25 spec-level laws, then plan_* and
                             resolve_lanes
  PROOF.bend                 one def per law
  proof/
    lst.bend                 Nat and list facts, copy over an append
    run.bend                 runs: join, append, split (laws 1–3)
    sz.bend                  derivation sizes (fuel measures)
    pext.bend                prefix extension, growth (laws 4–7)
    dist.bend                distance ≤ 32768 (law 8)
    win.bend                 32 KiB window suffices (laws 9–10)
    subst.bend               history replacement (laws 11–14)
    valid.bend               ok/bytes preservation, marks (laws 15–17, 20)
    lenc.bend                every length is at least 1
    back.bend                out-of-range ⇒ invalid marker (laws 18–19)
    mem.bend                 member reset, members split/join (21–24)
    crcc.bend                CRC-32 combine (law 25)
-- implementation phase --
  plan.bend                  planner: stats → cs, mode, keys, caps, views
                             (done; laws plan_*)
  specm.bend                 model for the plan_* and resolve_lanes
                             statements: lanes/bytes of a mirror tree,
                             holds16, wok (definitions only)
  proof/plan.bend            planner proofs, lemma E for the batch loop
  proof/resolve.bend         lemma D (resolve_lanes)
  tests/{plan,resolve}.bend  compiled runtime tests
  find.bend                  finder (runs; a guess, nothing to prove)
  pair.bend, acc.bend        two-plane decode and accept (done, proved)
  chain.bend                 regions, chain, resolve tree (runs; unproved
                             but for its reader's step)
  resw.bend                  acc_res by words (runs; unproved)
  tests/pgunzip.bend         the driver: pgunzip IN OUT TOUT K
  resolve.bend               rmap on arrays (done), CRC tree (parcrc style)
  pgzip.bend                 par_inflate, the driver over batches
  proof/{complete16,accept,chain,term,eq}.bend
```

Laws and proofs stay out of modules that programs import: the
implementation modules import specx.bend only for types, if at all.
pgzip depends on deflate, gzip-frame and crc32, and none of them depend
on it, so deflate's gate is unaffected.

## 5. No law changes

No LAWS.bend statement in deflate, gzip-frame, crc32 or tar has to
change. The spec-level laws hold of SPEC.bend as it is, because history
elements are already `List<U32>`, so markers are legal history values.
par_inflate_eq feeds the existing statements. The things that would force
a change are all avoided by construction:
- a thread count or chunk-size parameter on `run_extract`;
- a different prefix-before-error behaviour;
- an unproved 16-bit decoder.

## 6. The program, measured (2026-12-16, M4: 4 P + 6 E cores)

`tests/pgunzip.bend`, TOUT 800, K 4, output not written, best of 5, wall
seconds (peak RSS in MiB):

| Silesia tar from | t1 | t2 | t4 | t10 |
|---|---|---|---|---|
| gzip -6 | 1.03 (275) | 0.58 (299) | 0.39 (304) | 0.29 (328) |
| pigz | 1.08 (289) | 0.66 (317) | 0.47 (323) | 0.39 (346) |
| libdeflate | 1.11 (290) | 0.63 (315) | 0.41 (323) | 0.32 (347) |
| our tar -czf | 1.12 (290) | 0.67 (312) | 0.48 (316) | 0.40 (329) |

- The sequential Bend reader takes 0.52 to 0.58 s in about 3.5 MiB, so
  two threads do not win; four give 1.1 to 1.4x, ten 1.3 to 1.9x (the
  sequential times, but for our tar's file, include writing the output). xpar2's
  C takes 0.257 s (t1), 0.096 (t4) and 0.057 (t10) on the gzip -6 file.
- A region costs about twice the sequential decode (two planes); about a
  quarter of the threads' time is idle in fork rounds. pigz's empty stored
  blocks stop regions at places the finder does not recognise.
- Many small members (multi.gz) are slower than sequential: 0.65 s at t10
  against 0.58.
- Identity: the four files above and 23 edge files agree with `gzip -dc`
  in bytes and in good/bad status, except `truncated.gz`: 13,081,999 bytes
  against gzip's 13,041,664. Ours decodes further, and its last bytes (from
  13,081,984) are made up from the zeros read past the input's end; the
  sequential Bend reader does the same (13,081,992 bytes). Both end "bad
  data".
- Building: `bend -o` alone does not finish in 5 minutes or 4 GB at -O3.
  The emitted C marks calls in conditions `HOT` (always_inline), which
  copies big functions many times. `tests/noinl.py` marks them noinline
  and drops HOT at their calls: 2 s, the same speed. Emit with `bend
  tests/pgunzip.bend -o x.c`, run `noinl.py x.c 60000`, then `clang -w
  -std=c11 -O3 x.c -lm -lpthread`.
