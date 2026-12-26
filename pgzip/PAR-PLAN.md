# Parallel gzip decoding in Bend: plan

Status 2026-12-16 (xpb 7). `par/` holds the decoder that is to replace the
one in this directory (`chain.bend`, `pair.bend`, `acc.bend`, ...: two byte
planes, one thread resolving). Both are here until the new one is proved.
**Neither may be used outside pgzip/ yet**: `par/chain.bend`, `par/find.bend`
and `par/run.bend` say so in their first line. The earlier plan, with the two
planes' proof in full, is this file at 1ef02fb; section numbers in the old
files' comments (and par/find.bend's) are that version's.

## Contents

1. The theorem
2. Architecture
3. Spec-level laws (proved, kept)
4. The proof: representation and lemmas
5. What is left, in order
6. The old design's proofs: kept or void
7. Laws to change (for approval; nothing is changed yet)
8. The program measured

## 1. The theorem

Let `dec(z, tout, k)` be run.bend's decoder as a list function: `start(len(z),
tout, k)`, then `next`, each read `want` asks for answered with z's bytes
through `fed`, until the status is not RGo. It gives the bytes put out and
the last status. To be stated (names: gzip-frame/SPEC.bend):

```
law par_complete:
  for z, out, tout, k
  for v: G.Gzip<z, out>
  for isb: Sp.is_bytes(z)   for okz: BL.large(z)   for ok: BL.large(out)
  for hz: 8 * |z| < 2^32
  {dec(z, tout, k) == (out, RDone{})}

law par_rejects:
  for z, out, tout, k
  for v: G.Damaged<z, out>
  (the same isb, okz, ok, hz)
  {is_done(snd(dec(z, tout, k))) == False{}}
```

- `tout` and `k` are any U32: the plan is not in the statement. Neither is
  the thread count: the program is pure and `par` in Bend has no effect on a
  value.
- The finder is not in the statement either, but the chain's lemmas take
  regions decoded from **any** key, so nothing is ever proved of find.bend.
- **k is free (xpb 32).** run.bend once moved a batch's start by (p + cs
  : U32) a region, so by k cs mod 2^32: with tout = 0 (cs = 64 KiB) and
  k = 65536, k cs = 2^32, the start never moved and `dec(z, 0, 65536)`
  never reached RDone (xpb 30's counterexample). Fixed in the program
  (owner, 2026-12-18): `go` reads nreg(size, cs, k) = min(k, max(1,
  ceil(size / cs))) regions a batch, cs being that batch's cs_of(t16, bt)
  (cs is chosen per batch, so the cap is where cs is known; start still
  makes k = 0 into 1). So par_complete holds for any U32 k, with no
  hypothesis on k. Steps 6 and 11 may assume, per batch, k cs <= size + cs
  (exactly k cs <= size + cs - 1, cs <= 384 KiB). A batch is read at p3
  only while the batch under way, two batches before it, started below
  size (bt_end), so p3 < 3 size + 2 cs and its positions stay below 4
  size + 3 cs < 2^31 for |z| < 2^29: nothing wraps. Hard caps on input sizes up to 2^64 are acceptable
  (owner) where a proof needs one.
- `hz`: a key is a bit position in a U32. `BL.large` allows more bytes than
  2^29. Keys are compared for equality only, and both sides are in one view,
  so positions modulo 2^32 may be enough; until that is proved, `hz` stays.
- Not claimed: equality with the sequential reader on corrupt DEFLATE data,
  and the bytes put out before a "not done". They can differ: see 8.

## 2. Architecture

```
input, read as K overlapping views a batch (run.bend: want, fed)
  |
  |- spec (one thread a view)
  |    find      a key: a dynamic block's header or a member's, or none
  |    seg_gr    decode from the key onto 16-bit lanes, markers for the 32 KiB
  |              before it; in chunks of 2^19 - 16 lanes; on through member
  |              ends, each trailer kept (Mk)
  |
  |- chain (one thread, beside the next batch's spec)
       adv       gzip-frame's reader, to the region's key
       ja_loop   the regions that follow one another, in order: the table of
                 each chunk's window from the chunk before (resw.next)
       res_tree  in parallel: res1 = lanes to bytes in place (resw.res_w), and
                 the CRC of each member's piece (Crc32.fast)
       ac_list   each taken over where the chain stands at its key: trailers
                 checked and CRCs joined (comb), the region's reader and bytes
                 become the chain's
```

| file | what | proved |
|---|---|---|
| lane.bend | the Huffman loop on lanes | yes (lcopy, lsym, lloop) |
| seg.bend | stored blocks, slices, a segment to a stop bit | yes (lstored, lhuf, lstep, lseg) |
| mark.bend | marker lanes | yes (lnext) |
| resw.bend | window tables, resolve in place | yes (ltab, lres, lnext) |
| comb.bend | CRC-32 of two pieces | yes (lcomb) |
| chk.bend | the reader's bits against the input's | yes (lchk) |
| find.bend | keys | never needed |
| chain.bend | chunks, members, jobs, accept, rounds | no |
| run.bend | batches, views | no |

Three points the proof depends on:

- **The chain is the reference.** It is gzip-frame's reader with a window cut
  to 32 KiB. A region counts only if the chain stands at its key, at a block
  boundary, so a wrong key costs time and never bytes.
- **No window is guessed wrongly.** The first region of a run is resolved
  through the chain's own window (`win_copy`, `tab`), each later chunk through
  the table made from the chunk before. So there is no comparison of windows.
- **A chunk may end inside a block.** `ja_ck` gives it a reader that looks like
  a block boundary although nothing may be decoded from it. Proof duty: the
  chunk after it is always in the same run and is always taken over, unless a
  trailer in between is wrong, which ends the decoder.

Edits made for the proof (speed unchanged, 8): `comb` uses crc32's proved
`mul`; `res_w` no longer clears the last word's tail; `tb_win` carries its
entry index; `mk_arr` takes its word count; and a **bug fix** found by
writing the theorem for any plan: the trees of regions and of jobs joined at
most 2^8 leaves and lost the rest with their input, so for K >= about 100 on
data with several chunks a region a valid file never ended. They now join
2^32, and K = 0 counts as 1 (a batch of none never moved on). The tool's
K = 8 could not reach either.

## 3. Spec-level laws (proved, kept: `LAWS.bend`, `PROOF.bend`)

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

## 4. The proof: representation and lemmas

The old design needed facts about marker values. The new one does not: the
proof never speaks of markers once a region has started.

- A **table** `T` (2^16 words) says what each lane value stands for.
  `Tb.TW(T, W)`: entry b < 256 is b, entry 256 + i is byte i of the window W,
  every entry is a byte.
- `R.rep(T, e, t, os)`: the lane tree t (2^e words, two lanes each) **stands
  for** the bytes os (newest first) through T.
- The state of a region is wstep's snapshot with wstep's own invariant `INV`,
  over the **true** bytes os, and an array that stands for os. So each step
  lemma is deflate's, with `rep` where it has the packed window. Most files are
  written by a `gen_*.py` from the deflate proof they follow.
- Marker lanes stand for any W of 32 KiB through any table for it. Hence a
  region decoded before its window is known is the true decode, for whatever
  window the chain turns out to have.
- `Rs.BA(e, y, os)`: the bytes of the array y from 0 are os's; past them
  anything. This is what a resolved region has (not `packr(os)`).

### 4.1 Proved

In `par/proof/`, imported by one of the gate's roots (PROOF.bend,
PROOF-PAR.bend, PROOF-PAR2.bend, PROOF-PAR3.bend, PROOF-BAD.bend,
PROOF-PAR4.bend, PROOF-PAR5.bend: see 8). `A(x)` is `Arr.AR.toArr(x)`; the
size and range hypotheses are left out here (`B2(e)` is `Nat.double(P2(e))`,
the lanes of 2^e words).

| lemma | statement | needs |
|---|---|---|
| lrep | `rep`, and what one lane or one word written does to it | |
| lcopy | a copy of `len` lanes from `dist` back: `rep(T,e,t,os)` gives `rep(T,e,t',copy(len,dist,os))` | lrep |
| lsym | one symbol of the loop: literal, end, length, distance | lcopy |
| lloop | `Ln.codes` on a reader that views the tokens' bits leaves lanes for the tokens' bytes | lsym |
| lstored | `st_words`, `st_copy` append the input's bytes | lrep |
| lhuf | one Huffman, stored or header slice keeps whuf's `GI` | lloop, lstored |
| lstep | one slice from any snapshot: `INV` again, the measure falls | lhuf |
| **lseg SEG** | `INV(.., F, G, os, pos, s)`, `rep(T,e,Ga,os)` => `RQS(P.seg(fuel, lwz(s, Ga), lim, eof, stop), .., os)`: the state is a snapshot's whose lanes stand for os2, os2 extends os, `INV` holds for it, and it stopped at the end, at a boundary at or past `stop`, full, or short of input | lstep |
| **lstart SEGS** | the same for `P.seg(wfuel, start_at(A(view), b, j, n, A(Ga), pos), ..)`, from `INV` at the restart snapshot of key (b, j) | lseg, aseg's STA |
| **lchunk CHUNK** | `INV(.., F, G, os, pos, s)`, `TW(T, tk(k,os))` => `RQS` of `P.seg(fuel, Wz{reader of s, mk_arr(16384n, e), pos2, phase of s}, ..)` for the same F and T, history `lapp(dp(k,os), G)` and window `tk(k,os)` | lseg, lnext, gd6's OSLX |
| **lchunk CARRY** | o stands for os through T, `TW(T, W0)` => `Rw.next(A(o), pos, A(T), A(blank))` gives back o and T, and a table n' with `TW(n', tk(k,os))` | lnext |
| **lnext NEXT** | CARRY for os = `lapp(W, old)` | ltab |
| **lnext MARR, MARKS** | `mk_arr(m, e)` holds the markers; they stand for W through any T with `TW(T, W)` | ltab |
| **ltab BLANK, TAB** | `blank()` has the 256 bytes; `BA(e, w, W)`, `|W| = 32768` => `tab(A(w))` is A(T) with `TW(T, W)` | |
| **lres RESOLVE** | `rep(T,e,t,os)`, `3 + |os| < B2(e)` => `res_w(A(t), pos, A(T))` is A(y) with `BA(e, y, os)` | lrep |
| **lcrc CRC** | `BA(e, y, lapp(top, rev_onto(xs, acc)))` => `Crc32.fast(A(y), |acc|, |xs|, p) == (A(y), Crc32.list(p, xs))` | crc32's fast_any |
| **lcomb COMB** | `comb(c1, c2, n) == crc_shift(to_nat(n), c1) ^ c2` | crcj |
| **lcomb JOIN** | `comb(list(p, xs), list(0, ys), |ys|) == list(p, xs ++ ys)` | COMB, law crc_combine |

Style notes. Keep 2^15, 2^16 and 32768 abstract (`+P`, `+hP: {P2(16n) ==
P}`): a "Maximum call stack" in the checker nearly always means it is
unfolding one of them. Write program counts as `16384n`, not
`U32.to_nat(16384)`. An equation between states holds a linear array, so a
lemma's result is an existential (`RQS`, `RW`, `NX`, `MA`, `AT`).

## 5. What is left, in order

Each step is a file of its own, checked by `bun tools/rchk.ts
pgzip/par/proof/NAME.bend` and then the gate (8: seven roots; a new file
goes into the root of its kind, the run of regions' into PROOF-PAR3.bend,
the views' into PROOF-PAR4.bend or PROOF-PAR5.bend).
"Uses" lists only what is new.

1. **`lgr`: a region made of chunks** (`gr_go`, `sl_put`, `gr_bits`, `gr_ph`).
   Model of a region: a list of `Ck{t, W, os, bp, ms}`, `cs == arrs(ks)`. `CHS(T0,
   W0, ks, W)`: each chunk's lanes stand for its os through a table for its W,
   and the next W is `tk(32768, os)`. Statement: from SEGS's result, `gr_of`
   keeps `CHS` and gives either a done region or a state SEG or CHUNK takes.
   The header bits `F.bits32` reads only decide whether to go on: no fact about
   their value is needed. Uses: lseg, lchunk. **Done** (lgr.bend): the state of
   a region is `GW` (done `GD` or live `GL`), its chunks `CU`; SEGM, NCH, GOF.
2. **`lmb`: on through members** (`mb_*`). At `PEnd` the INV gives the byte e
   where the trailer starts. If the checks pass, the next member's derivation
   (law gzip_members) gives INV at (q, bit 0) for any history: `MSTART`. Two
   duties: `gz_body_at` agrees with the header of `G.Member` (gzip-frame has
   this for its reader), and e's `le32_at` reads are the trailer's values. For
   `Damaged` the region just ends (`mb_no`) or its checks fail. Uses: mstart.
   **Done** (lmb.bend, PEND), for every kind of input (gs4's K), but for what
   a region finds after a bad trailer (PB): that is garbage, see 3.
3. **`lspec`: the loop** `seg_gr`, by induction on g: for every W and every INV
   at the key, `spec`'s region is `CHS` plus members (`MSS`) and the last
   state's INV. Uses: 1, 2.
   **Done** (lspec.bend, REGN; lev.bend: its constant facts hold for 2^18
   words). Its case `GX`: the region passed the bad trailer of a damaged file;
   left for `par_rejects`: what is decoded from there on changes no lane
   before it and no trailer noted before it.
   **GX done**: lfr..lfx, lgx (REGB: a region from a true key is good, or has
   the bad trailer noted with its chunk's pieces refused, or ended past
   pl_lim), lvk (any key gives its view back), lft (sx_of: good regions
   count; a bad one is SNone or SGot with that chunk whole: BJOB, BACC; the
   limit check in sx_of, 330eb52, is needed: without it a file with a bad
   CRC followed by long garbage matches was accepted at 4 and 10 threads).
4. **`lchk`**: `bits_check` true means the reader's buffer is the input's bits,
   hence INV at the restart snapshot (`REST`'s conclusion, with chk.bend's
   CHK replaced). `ready` adds `pos <= 32768`. Uses: rest.
   **Done** (lchk.bend: CHK, RESTB, READY).
5. **`lcut`**: `rebase`, `roomy`, `win_copy`, `flush`. `lw_loop(8192n, ..)` copies
   the last 32 KiB: `BA(e, y, os)` gives `packr(e', tk(32768, os))`, the form the
   chain's reader invariant `RI` needs (a word from its four bytes, then array
   extensionality). `RI` moves by OSLX; the chunk put out is out's slice.
   The same lemma serves the old chain.
   **Done**: lcut.bend (CUTL, WINL, REBASE, ROOMY, WCOPY: from any array with
   `BA(e, y, os)`, hence for a resolved region too; before the first 32 KiB
   the window is os over bytes J, WJ) and lmove.bend (MV: RI at any place and
   any status but RFull, for the cut window, the bytes cut off in G). `flush`
   only moves its arrays; that the slice is out's is left to 10.
6. **`lres1`**: `res1`: RESOLVE, then CRC for each piece (`po_loop`): the list of
   `Pc` is the list of (end, CRC, count) of the members' data. Uses: lres, lcrc.
   **Done** (lres1.bend: RES1, over lpc.bend's PCR).
7. **`lpk`**: `pk_loop` and `acc_rd`. If `RI` holds at the key, the trailers in the
   region are right iff the reader would accept them (JOIN), and `accept` has
   `RI` at the region's end; a wrong one gives `acc_bad`, not done. Uses: 6, SMN.
   **Done for right trailers** (lpk.bend, PK: every member that ends in the
   region passes; lacc.bend: ACC and AXL/AXF, the reader and its RI at a
   region's end, ACK at a chunk before its last; linvx.bend: the first
   region's window of less than 32 KiB, junk bytes below it). PKW: a wrong trailer gives PBad,
   whatever comes after. `acc_bad` from PKW: lbad (a bad status stays through
   ac_list, rounds, chain) and lend (ACLD: good chunks, the bad job, any jobs:
   a bad status; ENDB; BND/RND/DMODE: no damaged file's mode is done).
8. **`lac`**: `ja_loop`, `res_tree`, `ac_list`. Jobs of one run are consecutive
   chunks and regions; `jt_tree(32n, js)` keeps all and their order when
   `|js| < 2^32` (likewise `rt_tree`); every inner chunk is taken over (2, third
   point). Keys: equal modulo 2^32 and in one view means equal. Uses: 3-7.
   **Done**: lja.bend (TREE: every job is done, in order; JCK: a region's
   chunks before its last as jobs, with their tables and keys, from lgr's CS)
   and lac.bend (ACS: one job taken over; ACL: a run of chunks, RC). Left:
   RC from JCK's JL (needs 6's res1 for each job: lpk's PK gives the pieces),
   `ac_list` at the last job (lfin.bend's LAST is its `ja_fin`: the job, the
   next key and table; lacc's ACC and AXL its accept), and a run of regions
   (the next one's key and window from the one before: needs 9's views).
9. **`lview`**: `swap`, `give`, `unview`, `review`: RI moves from a view to a later
   one that holds what the reader has not read. Uses: aview's AVIEW.
   **Done** (lview.bend: SWR: RI at any place and any status, if the new view
   starts at or before the reader's first unused byte, ends no earlier, and an
   input's end stays one; its measure is below N2 + 4. SWAP, GIVE, UNVIEW,
   REVIEW: the program's functions).
10. **`lround`**: `ch_round`, `ch_rounds`, `chain`: RI is kept, and the chain is past
    the last view's stop or ended when the regions are used up. Uses: 8, 9,
    and `STJ`/`CST` (kept) for `adv`. Termination: `adv`'s fuel 65538 |z| + 8
    is above 2 ((|out| - put out) + m) + 1 (law output_bound).
    **In part**: lstepn.bend (CSN: one step of the reader in any view, the
    input's end in it or not: RI again and the measure falls, or it passed the
    stop at a boundary); lround.bend (CI: the chain's invariant, with the
    pieces put out; RB.W: `rebase` keeps it, and at most 32 KiB stay);
    lplace.bend (PLC: `place` as a record; ONG: a step from a cut window keeps
    CI and goes on (less input left, or more output), or `place` says done,
    or stk: the reader stands at a boundary with bits from before its view
    in its buffer). **Gap closed** (no Ws.INV field, no program edit): the
    reader never moves back in its view. lmono.bend (a slice that stays
    keeps the reader), lmseg.bend (gen_lmseg.py: proof/seg.bend's SEG, and
    the reader's rview is no longer at the end), lmstep.bend (NSTK: from RA,
    a step from a reader not stk is not stk; RBK: rebase keeps stk; ONN:
    ONG's outcome without stk), ladv.bend (ONC: from the cut chain with CI,
    live and not stk, one step keeps CI, makes progress or is done, and is
    still not stk), lons.bend (ONS: RB.W joined to ONC, from the chain before
    its cut; the reader, place and pieces are rebuilt from lplace's ZE/OCE
    and lround's PA data, so each lemma gets its own copy), ladvn.bend
    (gen_ladvn.py; ADVC: `adv` by induction on fuel. From a chain with CI,
    not stk, and m + |out| < f + L (L = cps + |G|) or already done, adv ends
    at place(c') with dn, c' with CI and not stk (AQ). The chain is affine,
    so it is taken apart into data (Cd: Zf, Pl, Od list, the U32s; RGo) when
    it goes on (ADVS, CE); f = 0 contradicts L <= |out| (LOUT, from WF's
    SFX); ONQ's progress keeps the bound for f - 1 (MEAS)), lrnd.bend
    (gen_lrnd.py; ONE: adv with the rounds' fuel few() = 1 from a chain with
    CI, not stk: place(c') with CI, not stk, done at stop or with progress
    m2 + L(c) < m + L(c'); CEND: ch_end is ch_if on dn; RSON: the round at
    SOn), lswp.bend (SWP: `swap` keeps CI into the next view and the chain
    is not stk there, given hq: 8 bp >= bc + 8 (inb - base) and that its
    status is not damage), lswp2.bend (DESC/DESCK: a chain with CI is
    chs(cs) of data; NONE: ch_none on a view that is not empty is ch_if after
    ONE from the swapped chain; SGOT: the SGot round is ch_hit after ONE to
    the key; HIT0: ch_hit not hit is ch_if after ONE more), lnfl.bend (NFA,
    NFS: no adv step and no swap leaves the chain at RFull; the reader's
    steps, chain.bend's stepj, all end off RFull. A round that ended at RFull
    would say nothing of bp), lhq.bend (HQ: at a round's end, dn at the stop
    8 inb, not stk, not RFull, in a gzip file's mode, give SWP's hq: live
    from dn, RIn from its bytes left (the view 1027 bytes past inb unless at
    the input's end), RDone from bp = N, bc = 0; HBK), lrnx.bend (RNONE: the
    SNone round; RGOT: the SGot round when not hit; both ch_if after their
    steps, AQ1 in the new view, still not RFull), lful1.bend (gen_lful1.py;
    RR: roomy after the rebase to 2^13 words is the rebase to 2^e words for a
    window packr(e, os); FULF: ch_full when `ready` fails is ch_hit not hit
    from the chain rebased to 2^e words, so HIT0's ch_if and AQ1 hold),
    lful2.bend (gen_lful2.py; FULT: ch_full when `ready` passes, from the
    window packr(e1, os) and view tv, is ch_res after ja_loop from
    SGot{view tv, x, key} and Ja{[], A(T0), key, True, []}, TW(T0, os ++ J),
    J = lcut's WJ filling 32 KiB; takes 256 + 2^15 <= 2^16 as hypothesis hq,
    given by lful3's HQ), lful3.bend (gen_lful3.py; HQ, HPB: FULT's hq,
    hPb from the constants; the glue at ch_hit True over chains of
    variables: G0 ch_hit True is ch_full(ready(rebase(c, 13n))); RDY.n /
    RDY.c: not cut, `ready` gives the chain and and(okb, pos <= hist); cut
    (hist < pos, from = pos), the chain cut to packr(13n, tk(P, os)) at
    hist and and(okb, hist <= hist); HF + HF.n / HF.c: flag False, ch_hit
    True is ch_full(rebase(c, 13n), False), FULF's left side; HT.n / HT.c:
    flag True, ch_hit True is FULT's ch_res after ja_loop, window
    packr(e1, os) or packr(13n, tk(P, os)); ZBR, HRZ.n / HRZ.c: the flag
    False equation for lons's chain data, FULF's form). Composing HF with
    FULF inside one lemma overflows the checker's own stack (JS
    term_higher), so callers chain HF's equation with FULF's themselves.
    lmt1.bend (MTK: RM's parts at a block head, not last, okb passed and
    ck_b < N give MT at the restart snapshot r0(ck_b, .., ck_j, ..) at pos
    32768, floor 0 (gmf's INV.z), eof False (INVF), the window os ++ J of Q
    bytes (MTW: J's bytes before the output when os is short, which forces
    G = []; J = [] when os is full); INVP, MTP: another pos of the window's
    size), lmt3.bend (MTS: MTK fed to lft's SPGK at k = ck_q, the region
    spec_go finds from the key, SG over W0 = os ++ J), lmt2.bend (ACS.g,
    ST0, ST1: the first job taken over ignores the floor (accept sets
    AMem{32768}), so FULT's chain at the member's floor AMem{seen} may be
    read at sta's; SM0: the jobs ch_res takes over from FULT's chain are
    taken over from lac's sm0 (array 0, window w, CRC/count of D), given
    KH: the first job's key is where the chain stands; ACH: lhit2's AR from
    FULT's chain).
    lkh.bend (KG/KP/KB: res1 keeps a job's key, for any Po and CRC pair;
    KHX: the first of a region's jobs jrv(z, Con{JX, jl}, rest) stands at
    lja's JL's key0, so ACH's KH comes from the region's own JL; ACF:
    lhit2's ACR fed to ACH, the first region's jobs taken over from FULT's
    chain). ljr1.bend (ja_loop and ch_res over a run of regions, as data:
    Rg{jl, jx} a region's jobs, acc(rs) the jobs as ja_loop keeps them,
    jalln(z, rs, tail) a jrv per region in order; HT: good regions Hr
    (lft's gsx records) taken in turn, each step's equation (JR1's at rest
    [], flag True) a field; JLOOP folds them; STF/LOOPF/CLF: with the flag False
    every region goes to the rest; MISS: a region not taken puts the flag
    down; JLS/CHR: ch_res's list ju_list(res_tree(jt_tree(32n, ..))) is
    jalln (lja's TREE, the job count below 2^32 a hypothesis); RUNM (a
    miss ends the run), RUNL (the last region leaves the flag False),
    RUNE (no region left): ch_res after ja_loop is cr_of(ac_list(jalln
    ..)) with the rest in order). lmt4.bend (MTKP, MTSP, H32P: MTK/MTS with
    the window's size p a parameter and 2^15 as p2(e15), e15 == 15n, so
    no closed 2^15 is in their contexts: see "Checker note" below).
    ljr2.bend (HJ: lhit3's JR1 at the jobs of the regions before, rest [],
    as HT's H1 step when xh(x) is True and RUNL's when False).
    ljr3.bend (snx/SMN: when xh(x), lhit2's fin(s, out, crx(x, y, ..),
    inb) is lac's sta of the Sm snx(x, y, Dz, s, ..): the reader at a
    block head, not last, over the region's array y; SQX: it stands at
    xq(x, inb), SDX: its member bytes are Dz; ARN: lhit2's AR in that
    form; AC/ACRUN: the regions after the first taken over in turn from
    such Sm's, each by its equation, fold to ac_list over ljr1's jalln).
    **Gap (xpb 19) closed by a program edit (xpb 20).** Ws.INV does not
    say the reader's buffered bits are the input's, so a later region's
    key had no MT. chain.bend's ja_fin now runs CK.bits_check on the
    region's end reader (en_ck, en_br, en_ok): a next region is taken only
    if the check passes, else the chain goes on sequentially. Same bytes
    and speed (8); on Silesia (6 encodings, 1/4/10 threads, K 0 and 8) the
    check ran 4216 times and never failed. lfin: FIN takes the check's
    result (ok, hc), xok is lchk's okb at the end reader, and the flag is
    xk(x, z, I, N, d) = xh(x) && xok (FINX, FX, LAST); lhit3's JR1 and
    ljr2's HJ state xk. Then: lnx1.bend (MTNP: lgr's MTN with the size p a
    parameter; MTE: MT at the region's end restart snapshot lmt1 rk, in its
    own view, from RL's MT, the check and ck_b < N; MTV: MT moved to a
    later view, lview INVV and HBS) and lnx2.bend (SPV: a window byte seen
    from a later view; RSH/RKV: the moved snapshot is the restart snapshot
    at byte ck_b - sw of the new view; MTX: MTE, MTV and RKV joined: MT in
    the next view at r0(ck_b - sw, ck_j, ..) over lapp(tk(Q, os), []),
    the form SPGK takes; the view facts hq, hge, hb2, h32 are hypotheses
    for step 11). lkey.bend (KEYB/KEYJ: from ja_step's hit is_eq(8 inb2
    + k2, xq) with inb2 = inb + sw, no wrap in 8 (bp + inb) nor 8 inb2,
    and ck_b >= sw: k2 >> 3 == ck_b - sw, k2 & 7 == ck_j, k2 itself any
    word (its carry ruled out); QCM.i: the end reader's ck_q + cnt =
    8 bp, lchk's QV from the INV) and lnx3.bend (QCM: the same from lgr's
    MT; NXS: MTX + KEYB/KEYJ fed to lft's SPGK at k2, window size p ==
    32768: the next region spec_go finds in the next view is lft's SG over
    lapp(tk(Q, os), []), members dp(Q, os) ++ G; view facts hq, hge, hb2,
    h32, hI2, hX, hX2, hN and the table's hT0 are hypotheses). lar.bend
    (item 2's parts: RGD, a GS region's RG as data RD for RL and RE alike:
    chunks CS, table, window, pieces PS, the end byte (hat); JST: its
    ja_loop step, ljr2's HJ from lja's JCK and lfin's LAST, with its jobs'
    JL for lhit2's ACR and the next table T2 with TW(T2, tk(Q, os)), which
    is the next region's hT0 up to lapp(_, [])); lar2.bend (ACN: a region after the first that may be followed
    (xh), its JL, key0 == sq(s0) and D0 == sD(s0) for the chain s0 the
    region before left: lhit2's ACR, ljr3's ARN, one A1 step of ljr3's
    AC, the chain it leaves snx(x, y, Dz, s, ..) and its array y with
    BA(1 + e0, y, os)).
    lok.bend (GO: lft's GS as a record; REGO: lspec's GE in a mode with
    R4.isok(K) (KOk, a gzip file) is a good region, since GX holds
    R4.tg(K, tl), false there (NOTG); SPGO: SPGK so, never GB) and
    lok2.bend (NXO, MTSO: lnx3's NXS and lmt4's MTSP over SPGO: on a valid
    file the next region and the first region spec_go finds are good).
    lrs.bend (XM: how a region ends, XM1 at a block head, not the last
    block, with lgr's MT there (NXO's mt), or XM0, lfin's xh false; XMS
    from RL's snapshot, XHT: xh true gives XM1's data (XH); RJ/GOJ: from a
    good region's RG, lar's RGD parts, JST's step from the jobs of rs0 at
    the chain's key, and its XM, all over the same os, G, done, Dz).
    lrs2.bend (NR/GOR: GOJ from lok's GO, with the region's gsx equation;
    NRJ: the next region's records, NXO at the hit's key then GOR, the
    region's key kk == the chain's xq by the hit (Nt.ueq); NTW: JST's T2
    is NXO's hT0, TW over lapp(tk(Q, os), []) (lapp.nil: item 3's table
    part); XOK: the end's buffer check xok is NXO's hck at a block-head
    end; NHT: JST's step with xk true is ljr1's H1 step). lrs3.bend (FRJ:
    the first region's records, lok2's MTSO then GOR from no jobs (rs0
    = [], ch_win's Ja{[], .., key, True, []}) at its own key).
    Plan for the run (item 2's rest), learned at xpb 22: AC (ljr3) nests
    the earlier regions inside and fixes the jobs after them (tail), so
    it can only be built once every later region's jobs are known; and
    HT (ljr1) nests the later ones. So: (A) the regions as data first, by
    recursion over the views' Sx list, each from the one before (XH's MT
    -> NXO at the hit's key -> GO -> GOJ), independent of the chain
    states and arrays; (B) HT from that list (H1's es from JS's es with
    xk true; RUNL/RUNM/RUNE at its end); (C) the ac_list equation by a
    recursion over the same list, for any chain s with sq(s) the region's
    key and sD(s) its D0 (ACR's hk0/hD0; ljr3's SQX/SDX give them for the
    snx the region before left), each step ACR + ARN with tail the later
    regions' jobs (known from (A)); ACRUN/AC are then not needed. A hit
    SGot is spec_at(find(..)) of its view: spec_go(True, a, k, ..) with
    the view's array a (find gives it back: lvk's F_find.v) and key field
    8 inb + k, the form NXO takes.
    **Done (xpb 23): A, B, C** (root PROOF-PAR3.bend; the files are
    written by par/proof/gen_lrg.py). lrg.bend (A): the views as data (Vd:
    I, N, n, d, ok, k, inb, eof, vs, stop; vsx = the view's spec_go, vsxs
    the list), VC (the views after a region with each one's facts: the
    next view's start add(I, Sx), its EV, h6, hEd, sw, hN, hI2, hX2), and
    the run RN: RS (the last region: its flag is down, EL; the next
    view's region is not taken, EM, by HSGF from and(ok, 8 inb + k == q)
    false; or no view left, EE) or RX (flag up, the next region's run pv
    at the key xq and the jobs Con{Rg{jl, JX}, rs0}). STEP opens XH (the
    region's end: MT at SH{r, ..}) and takes the next region by lvf2's
    NRJV; BLD (fuel over VCZ) builds the run RN. RUN/RNR start it from a
    region's records (lrs2's NR: FRJ gives the first). **Step 11's lemma,
    done (xpb 24): the build never stops short** (vf, STK and BU are gone).
    lvf.bend: HIT (at a hit 8 inb2 + k2 == 8 (bp + inb) - cnt mod 2^32,
    no wrap on either side, so ck_q + cnt = 8 bp, ck_b = sw + k2>>3: hge,
    hb2, h32), HQ (hq from hge: three halvings of 8 - j leave at most 1),
    MRF (rinv and P <= N from MT), HXB (hX), HBN (ck_b < N when cnt >= 1).
    It needs four facts of the VIEWS, none of the invariants: V0 e8(inb +
    N) < 2^32 for this view (hV0, threaded as h6/hEd), and of the next
    (VN's hK2, hE2, hS2): V1 k2>>3 < N2 (spec_at's ok = is_lt(k2>>3, n2)),
    V2 e8(inb2 + N2) < 2^32, V3 e8(Sx + N2) + 64 < 2^32. All hold for valid
    input (the views lie in z, 8|z| < 2^32 by hz; Sx + N2 < 1 MiB). ck_b <
    N is NOT true from RG/MT in general (cnt = 0 and bp = N exactly, which
    a valid run reaches only when seg_gr's fuel runs out there, never; no
    fuel fact is carried), so it is not proved but routed around: lvf2's
    MTZ (cnt = 0: MTV moves the reader to the next view first, MTE takes
    the snapshot there, where hbn is the hit's b - Sx < N2 and the buffer
    check is trivial, buf = 0), then rewritten to MTX's form; NXOM/NRJM
    are lok2's NXO / lrs2's NRJ over the next view's MT however it came;
    NRJV splits on cnt. No program change. lrun1.bend (B): RUNB, ch_res
    after ja_loop over vsxs(vds) from Ja{jts(z, ones(acc(rs0))), A(T0),
    kc, True, []} is cr_of(ac_list(jalln(z, rjobs(r, rs0), []), ..,
    rkey(r)), vsxs(rvt(r))): each RX by JST's step (lrs2's NHT), the end
    by ljr1's RUNL / RUNM / RUNE (hn: the job count). lrun2.bend (C): rjf
    (the jobs in order), JLL (jalln over rjobs = jalln over rjf), ACX:
    from any chain s0 at the first key (hq0) with its member's bytes
    (hD0), ac_list(rjf(r, tail), sta(s0, oc), ..) == ac_list(tail, fin(s,
    oc, crx(x, y, Dz, s, eof, ..), inb), ..) for the last region (CE),
    each step lhit2's ACR, then ljr3's ARN and SQX/SDX for the next. AC /
    ACRUN are not used. lrun3.bend: RUNC joins them from no jobs before
    (rs0 = []) when ch_res's chain is sta(s0, oc) (hcb): ch_res(..) ==
    cr_of(ac_list([], fin(..), ..), vsxs(rvt(r))) (CF).
    **First region glued (xpb 25)**: lrun4.bend (gen_lrg.py). KHR: the
    run's first job stands at the key kc (lkh's KHX on the first
    region's JL); RUNF: lrun3's RUNC for the chain FULT hands ch_res
    (lmt2's SM0 reads it as sm0 at floor AMem{seen}; hc/hcn its
    member's CRC and count); KQS: the chain's key 8 inb + ck_q is
    sq(sm0) = 8 (bp + inb) - cnt (no wrap: hX; ck_q + cnt = 8 bp: hQC);
    FRR: the run from lrs3's FRJ via lrg's RNR (W0 = os ++ J, kc = 8 inb
    + ck_q of the reader); FWV: ch_win's Con{SGot{..}, t} read as the
    views' vsxs (hx) at the run's key (hkey); FIRST joins them: ch_full's
    True branch is lrun3's CF (every region taken over, ending at the
    last one's fin). lrg's VC gained VF: a view whose spec_go did not
    run (ok False: empty past the input, or no key) ends the views'
    facts, the run ending there (EM), so a producer need not give V0-V3
    for views past the input (whose starts may even wrap).
    **Job count H2 (xpb 25)**: lhn1.bend and lrun5.bend (gen_lrg.py).
    lrg's VN gained hP1 (Sx >= 1: the next view starts at least a byte
    later; true for the tiling, cs >= 64 KiB). RNL: a run's regions are
    views whose spec_go ran (lhn1's OKH: hsx is an SGot, spec_go with ok
    False an SNone), so RNZ < lead(vds); VLD: from the first view's VC,
    8 (inb + lead(vt)) < 2^32; RNB: b6(RNZ) <= 2^32 (lhn1's FIN), i.e.
    a run of at most 6 jobs a region has at most 2^32 jobs. Left of hn:
    H1, each region adds at most 6 jobs (1 + its chunks, at most 5 by
    seg_gr's room). Its arithmetic is easy (ja_step adds 1 job a chunk and
    1 for the end), but the lemmas over seg_gr/gr_of/ja_cks act on runtime
    values (W.Wz, List<&1, Ck>, Ja), and the checker counts a runtime
    variable's uses in runtime AND ghost argument positions (only erased
    ones are free): "consumed more than once". seg_gr's induction needs
    the next segment gr_of(seg(x0, ..), cs, ms) twice (the recursive call
    and the chunk lemma over gr_of), and matching an erased variable is
    refused, so the plain induction is rejected. Ways out: one lemma over
    gr_of that takes the rest of the induction as a function argument
    (forward references are refused, so no mutual recursion), or Data
    shadows of the segment as lgr does for regions. Draft (rejected only
    for linearity) in the xpb 25 notes.
    **Job count H1 and hn (xpb 26)**: lhn2.bend, lrun6.bend
    (gen_lrg.py). The linearity block is gone with lbad's VP (a value
    with what is known of it): each lemma over a runtime value returns
    VP(T, Q, f(..)), the value made once with its fact, and the next
    lemma runs inside BIND's continuation (seg_gr's recursion included,
    as lvk's C_seg_gr.v). gr_of's chain (C_sl_put.v .. C_gr_of.v) gives
    GK<g, L> (Data: chunks C, act-is-1 A, C <= L + [A]); seg_gr keeps
    GJ<g, room> (C + room <= 4 + [A]; SS/AR2: the room drops by one
    exactly when act is 1) and ends below 6 (SEG.v); fit_cs keeps the
    chunks (FCS.v), so spec_go's region has at most 5 (SPC, VSC). Jobs:
    ja_cks adds one a chunk (JCKS.v), ja_fin one (JFIN.v), a step at
    most X + 1 (JST.v); RJ6: a region of lrg adds at most 6 to jr (lja's
    lnm(ones(acc rs))). lrun6 RJS: a run adds at most b6(RNZ r)
    (induction over RN with live copies rsc/T0c/kcc of the erased
    indices: the run must be the first non-erased argument that
    changes); HN = lrun3's/lrun4's hn from lrun5's RNB and lhn2's ONR0
    (rvo keeps the count). lkey2: KEYQ, FIRST's hkey from ch_at's hit
    (is_eq(8 (bp + inb) - bc, key) with hX, hQC, by lrun4's KQS); KEY0/
    KEYH: a hit at 8 inb + k gives k == ck_q (lkey's KN at sw = 0).
    **Step 3, the views run.bend gives (xpb 27-28)**: PROOF-PAR4.bend and
    PROOF-PAR5.bend. lvw0: run.bend's view sizes (vw_n <= cs + look and
    <= what is left of the input, VIN: a view in the input lies in it, the
    next one starts cs later: NWR, HNV). lvw1: a region read with z's bytes
    (vwa: packr(d, win(z, p, n))) and its view vdk(.., k) for a key k.
    lvwr: VWR, the region's decode C.spec is the view's vsx at find's key
    (SPQ: spec is spec_go from find's key on the region's own array, via
    lvk's F_find.v). lvw2: a batch's views bvs(ks, ..) from a key list,
    kys = find's keys, and VCB: the views after a view in the input with
    lrg's VC facts (VF when a view's spec_go does not run, VN with hP1,
    hN, hI2, hX2, hK2, hE2, hS2, EV, h6, hEd), VW0 a running view's V0.
    lvw4 (gen_lvw4.py): cs_of's range CR (16..96 << 12 by enumeration
    CSU), and the constant facts HC0, HC1, HC3, HZC, Z32 from 8|z| <
    2^32. lvw5: VCB and a view's own facts (VO) at look = 130048, d = 17.
    lvw3: BATCHK, a batch of 1 <= k <= 2^32 regions from p (run.bend's
    leaves rtq) through rt_tree, specs, st_list and found is the chain's
    vsxs of bvs(kys(k, ..)), in order (TREEV over a tree model whose
    leaves carry position and key, KT: each key is find's).
    Check cost (stock checker): a conversion first compares with no def
    unfolded and, if that fails, unfolds both sides; arguments of a stuck
    match are compared, so a closed subterm is evaluated in full on both
    sides: find's kr_tab() (kr_fill over 4096) makes any compare of two
    copies of find(..) or spec(region) cost ~45 s, and closed powers
    (P2(29n), Bd(17n), 131072n) overflow the stack. So: each unfolding
    lemma is stated once over variables (SPQ0 is the only one that
    unfolds find), used by instantiation; keys are data (a list, the
    leaves' field) with KT/kys tying them to find; 2^k facts over k with
    e32 rewrites (DBL, BD, TOUP, HED). lvw1/lvw2/lvw5 do not import lvk.
    Left (the first region's glue is done but for the caller's facts;
    hn and the key from the hit are proved (xpb 26); the old text
    follows) (FULT's chain is lkh's sm0 with
    ACF/Lm2.ACH's Cb form: RUNC's hcb, hq0, hD0; FRJ -> RNR; the views
    list of ch_win as vsxs, i.e. Con{SGot{..}, t} with the first view's
    spec_at), the view facts V0-V3 from the views (the run's
    producer), the job count hn (per region at most CMAX = 4 chunks, 5
    jobs: an induction over seg_gr's room, gr_of adds a chunk iff act ==
    1; regions in a run at most 2^13 from cs >= 64 KiB and |z| < 2^29;
    neither is carried yet), the
    window substitution (FULT's ghost window os ++ WJ against RM's os: WJ
    depends only on packr and length; TW for SPGK's hT0; after ch_res the
    chain's window is A(y), while RI is over packr windows), outputs via
    lround's PUT; the rounds' measure and ch_rounds/chain, and the views'
    facts from step 11 (HY of each view, stop = 8 inb of the next, inb -
    base <= N, the 1027 bytes, EOK, the job count for JLS).
    **Window substitution, step 4 (xpb 29)**: lws.bend (gen_lws.py for
    FRN/FRC; root PROOF-PAR3.bend). lful3's HT.n / HT.c give FULT's T0
    with TW over the chain's window then WJ; FRR (lrun4) takes any J with
    |os| + |J| = Q and TW(T0, os ++ J). Not cut (pos <= hist): os is RM's
    own window, J = WJ(packr(e1, os), 8192, pos - hist, os), WSN.l its
    count. Cut (hist < pos = from): the window is tk(P, os), the rest goes
    to the history (WSC.i: gd6's OSLX at the floor mem_floor(hist, seen)
    via DROPM, as lmove's MV.RM; WSC.d: the bytes lapp(os, G) unchanged),
    J = WJ(packr(13, tk(P, os)), 8192, hist - hist, tk(P, os)), WSC.l.
    FRN / FRC: FRR with those J, hl and hI / hD, hT0 being HT.n's / HT.c's
    TW, so the first region's run RN comes straight from ch_hit's chain.
    Not yet: the RM parts of the chain at the hit (RI at AMem with the
    snapshot at a block head, not last: the caller's place says
    at && go), feeding HT + FRN/FRC + FIRST in the rounds (step 6).
    What steps 5-7 need (read at xpb 29, nothing of it proved yet):
    step 5: lac's Rm/RC and lhit2's AR carry each chunk's key, pieces and
    trailers but not the bytes of its window: AR keeps BA(e1, y, os) for
    the last y only. nxm puts out Om{to, em, pos - em}, and lround's PUT
    turns OUP over sta(s) into OUP over sta(nxm(s, r)) given BA(ey, to,
    os_s), |os_s| = pos, em <= |os_s|, SFX(out, os_s ++ G_s) and
    |os_s ++ G_s| = hist + |G'|. So each Rm (or a record beside RC) needs
    its chunk's os with BA (lja's JCK, lres1's RES1), threaded through
    lhit1/lhit2 AR, ljr3, lrun2's CE and lrun3's CF, which must then give
    the run's end chain CI (RI: lacc's AXL; OUP: the fold of PUT).
    Step 6: an invariant over Cr (CI, base, rest = vsxs of the views
    left, or Con{SOn{end}, ..} after a run) kept by ch_round's cases
    (lrnx RNONE/RGOT, lrnd RSON, lswp2 SGOT then the hit: HT.n/HT.c,
    FRN/FRC, lrun4 FIRST), with RM's parts at the hit from RI at AMem and
    place's at && go; a measure (input left, views left); ch_rounds,
    chain; step 11 from lvw3 BATCHK / lvw2 VCB. Step 7: `dec` (section
    1) is named by par_complete but defined nowhere: a list driver over
    run.bend's start / next / want / fed needs a definition (and fuel, as
    run.bend's loop is the caller's) before the law can be stated.
    **Step 5, part 1 (xpb 30)**: lput0.bend (PSX: a region's window
    only grows, from lgr's PS; BYL: the bytes of lac's chunks rs, each
    one's window y holding os (BA at 1 + e0), pos = |os|, Q <= |os|, os
    extending the last Q bytes W of the bytes before (X1 = W ++ G), the
    bytes after it os ++ G; BYX: they only grow) and lput.bend (BI: what a
    chain Sm stands on, its window holding os, pos = |os|, em <= |os|, X
    = os ++ G, OUP(em, ..) of what it put out; HO: a hand-over to a new
    window, lround's PUT then BI on the new window, for nxm and for
    ljr3's snx alike (any other fields); FONE: HO at nxm; FOLD: BI along
    lac's RC given BYL and the output's SFX over the last bytes). lhit1's
    RJ carries BYL (indices e1, X0, G: RJ<z, s0, 1 + e0, W0 ++ G0, jl, Q,
    W, G, D, key>), RCJ builds it from JL (hat, hB, hw1, PSX of ps, TDG:
    tk(Q, os) ++ dp(Q, os) ++ G1 = os ++ G1) and RES's BA. lround's PUT
    takes its piece list erased (-oc; gen_lround.py). Left of step 5 at
    xpb 30 (done at xpb 31, below): AR, ljr3's ARS/ARN, lmt2's ACH, lrun2's
    CE and lrun3's CF carry BYL, BI at the region's end, and AXL's RI.
    **Step 5, part 2 (xpb 31)**: done. lhit2's AR (and ljr3's ARS/ARN,
    lar2's ACN, lmt2's ACH, lkh's ACF) carries |W| = Q and BYL from X0 =
    W0 ++ G0 to W ++ G (new indices Q, X0, W, G); lrs's RJ keeps the
    region's end as data (XA: XAL with lgr's MT, XAE with ME; GOJ builds
    it, lrg's RN gets it as field xa). lput2.bend: XSV (the output
    extends os ++ G at a region's end: MT by gd7's OUTS over wdi's FSFX
    of gsr's INV.S, ME by OUTS directly), XAX (lacc's AX by AXL / AXF),
    BIR (lput's FOLD along the region's chunks, then HO at ljr3's snx:
    BI(snx(..), oc, out, Wb, os ++ G), the window extension sw from
    lput0's PSX), BIX (that BI over the next region's X0 = (tk(Q, os) ++
    []) ++ (dp(Q, os) ++ G)). lrun2's CE and lrun3's CF (gen_lrg.py) now
    carry G, done, bi (BI at the last region's snx) and ax (AX at the last
    region's end, total stot(snx(..)), window packr(e1, os)), given BI at the
    first chain s0 over W0 ++ G0 (bi0; ACX, RUNC, RUNF, FIRST take Wb,
    bi0 and 2^15 = Q as p2(e15)). Left for step 6: the window of AX's RI
    is packr(e1, os), fin's reader window is y (BA(e1, y, os)): the
    substitution, and fin versus sta(snx(..)) at an ended region (XE).
    **Step 6, part 1 (xpb 36; root PROOF-PAR6).** The chain a run leaves
    has lwin's CJ (its window y, not packr(e1, os)), and it keeps CJ while
    it is done at its stop and through swaps; the first adv step that is
    not done cuts it (RB.JC) and it has CI again. So the rounds keep CW
    (CI or CJ). lcw1: Cj / chj / CJD (a live chain with CJ is chj of
    data: lplace's ZE on the twin's RA gives the Zf, OCE the piece list),
    so the chain can be used more than once (a live C.Ch is linear; a
    lemma that needs it twice takes it as data, as lrnx does with lswp2's
    chs); AQW = lrnd's AQ1 with CW (some j2) and ONEW (adv 1 from CW, not
    stk: CI by lrnd's ONE; CJ done at stop stays with no progress needed,
    else STEPG + RB.JC + ladv's ONC). lcw2: Cw = WI{Cs} | WJ{Cj}, chw,
    CWD (needs isok K); SWCW (the swap into the next view keeps CW, m2 <
    4 + N2, not stk; CJ by SWP/HBK/HQ on its packed twin, lful3's ZBR
    copied so the twin's buffer is explicit); the equations ENONE (SNone,
    n2 != 0), EZERO (n2 = 0: Cr{c, base, t, False}), EGOT (SGot: ch_hit
    on hitf after one step to the key), EMISS (ch_hit False: ch_if after
    one step to stop2); the rounds RSONW, RNONEW (each: equation, AQW,
    nfc) and RGOTW (SGot's first step: AQW to the key, nfc; on a miss,
    ONEW from that chain with the view's stop2 and EMISS give the round).
    Not yet: (a) the Cr invariant itself (current view with HY at base and
    its stop, CW, not stk, nfc, isok; rest = the views left, or
    Con{SOn{stop}, views}) with a relation for consecutive views (hs,
    hib, hst: the last stop = inb << 3, hSN, hr, hN, EOK, HY at stop2 and
    key, empty SNone skipped); (b) the measure: B * |views left| plus, at
    SOn, 1 + m + |out| - (cps + |G|), with B > 4 + N + |out|; AQW's
    progress m2 + L < m + L2 makes it fall only with L <= |out|: ladvn's
    LOUT gives it for CI chains at RGo (chd), CJ from its SFX, but a CI
    chain at another status needs a lemma (or: such a chain is not go, so
    its SOn round is done and the views count falls instead); (c) the hit
    (HT.n/HT.c, FRN/FRC, FIRST from RI at AMem and place's at && go; HT.c
    fixes the window packr(e1, os), so CJ needs its y variant), RCR/RCX to
    case B (RCR gives CW but not HY, stk, nfc: the run's lemmas must carry
    them); (d) ch_rounds/chain by induction on n with that measure.
    xpb 36's gate (stock 6dda2093, FULL, no TRUST, one call): PROOF 153,
    PAR 181, PAR2 321, PAR3 336, BAD 256, PAR4 232, PAR5 366, PAR6 224 s.
    **Step 6, part 2 (xpb 37; lcr1, lcr2 in root PROOF-PAR6).** (a), (b)
    and (d) are done up to the hit; (c) is not. lcr1: the measure's
    bounds: RIM (RI's m < 4 + N, from RM/RT/RH/RS's equations; bad
    statuses by isok), CWM (the same for CW), LOW (a CW chain that is
    going on, pgo, has cps + |G| <= |out|: CI from ladvn's ADVS (R2T) and
    LOUT, CJ from its SFX); Nat facts, SUBP: L2 <= o and m2 + L0 < m0 +
    L2 give (m2 + o) - L2 < (m0 + o) - L0. So the open case of (b) is
    settled: a CI chain at a status other than RGo is not go (pgo False),
    its round is done and the views count falls. lcr2: the state between
    rounds is data Cz (Cw, j, the view d I N n eof P v base stop, G, m,
    son: the rest starts with SOn{stop}, vds: the views left as lrg's Vd)
    and crz(cz, h) its Cr (rest = rst(son, stop, vsxs(vds))). CRI: HY at
    base and stop, CW, not stk, nfc, son or done at the stop (dn of
    place), and VR (the views left: RE none; RZ an empty SNone view; RN /
    RG a view whose region is SNone / SGot, with lcw2's view change hs
    hib hst hSN hr hN EOK, HY at stop2 (and at the key for RG), 4 + N2 +
    |out| < B, the region's equation, then VR of the rest from the new
    view). mes = B * |vds| + (son ? 1 + (m + |out|) - (cps + |G|) : 0).
    STEPR (after AQW: the next state, its SOn part <= 4 + N + |out| and
    below the last); RSO (SOn), RN1 (SNone), ROUNDZ (empty SNone), ROUNDG
    (SGot, not a hit: RGOTW, EGOT, EMISS, ONEW from the key's chain);
    ROUNDN: a round from CRI that is not a hit (hitr False) gives CRI,
    the measure not up, and down unless fin (no view left). ROUNDS (by
    induction on k; the recursion is passed as a function, since a def
    cannot use a later one) and CHAIN (C.chain = ch_rounds from crz): RO,
    either RD (k rounds done: CRI, measure not up, and down unless k = 0,
    the chain halted, or fin) or RH (stopped at a hit: the k rounds are
    1 + p2 rounds from a state with CRI whose next round is a hit). A
    hit hypothesis as a function is not possible (a + parameter must be
    Data), hence RH. Left: (c), the hit's round from RH's state (HT.n /
    HT.c + FRN/FRC + FIRST, CJ's y-window variant of HT.c, the run lemmas
    carrying HY, stk and nfc), then gluing it with ROUNDS by the measure
    for par_ends. Mutants (probe, one per lemma, 49): 48 rejected at
    their own def by a type mismatch; STEPR's (two tried) rejected in its
    own def by a stack overflow only (weak; STEPB, which carries the
    proof, is real). xpb 37's gate (stock 6dda2093, FULL, no TRUST, one
    call, on 8c86ffe): PROOF 149, PAR 140, PAR2 229, PAR3 243, BAD 245, PAR4
    231, PAR5 368, PAR6 224 s.
    **Step 6 (c), part 1 (xpb 38; lhy in root PROOF-PAR6).** The hit
    round from a CJ chain (the window y a run leaves): lhy.bend (gen_lhy.py)
    is lful3's cut case over any y with perf and BA(ey, y, os): RDY.y (the
    rebase to 2^13 words cuts y to packr(13, tk(P, os)), ready's flag),
    HF.y (flag False), HT.y (flag True: FULT on the cut chain, T0 with TW,
    ch_hit = ch_res(ja_loop(..)); y survives only in the piece put out),
    RR.y (roomy after rebase to 2^13 words is rebase to 2^e words), SKR
    (the rebased chain is not stk, lmstep's RBK), FULJ (ch_full with the
    flag False is ch_hit not hit from rebase(c, e), lswp2's HIT0, given that
    rebase's RBR, which lwin's RB.JC gives for CJ, and SKR). A CI chain at
    a hit uses lful3's HT.n / HT.c / HF.n / HF.c and lful1's FULF as they
    are. Left for (c): (1) the flag-False round as RRX (the miss round's
    tail: AQ1W, STEPR in the hit view, the measure by hB as in lcr2's RG3),
    CI via lswp2's DESCK into FULF's data form; (2) the flag-True round:
    FRN/FRC (lws) and FIRST (lrun4) need lrg's RN over the views, built
    from lrg's VC facts, which CRI's VR does not carry: VR (lcr2) must be
    strengthened with lrg's VC (as lvw2's VCB gives them) or a bridge VR ->
    VC proved, and the run must consume a prefix of vds so the views left
    are rvt(r) with VR from the last region's view; then RCX's CW plus HY
    at (last region's view, its stop vs) from VR, stk and nfc of the chain
    the run leaves (fco + roomy: its reader is the region end's, lacc's AX
    gives RI; stk from AX's at-boundary bits, nfc from status RGo) give
    CRI with son = True, and the measure falls by B (one view at least is
    consumed) less the SOn part (< B by hB); (3) ROUNDS with the hit:
    ROUNDSB's hit branch from (1)/(2), so RO is always RD (no RH), by the
    same induction on k.
    **Step 6 (c), part 2 (xpb 39; lhf in root PROOF-PAR6).** (1) is done:
    lhf.bend (gen_lhf.py). RDY/RDYF: ready's flag after rebase 13 (rfl)
    for any window o; NFRB: rebase keeps nfc. HFO(c): ch_hit True at flag
    False is ch_if after one adv step from rebase(c, e) with lrnd's AQ1;
    HRJ1/HRJ0/HFJ1/HFJ (CJ: lcw1's CJD data, lful3's ZBR reader form,
    lhy's FULJ with lwin's RB.JC and SKR) and HRI1/HRI0/HFI1/HFI (CI:
    lswp2's DESCK data, lons's ZSPL, lful1's FULF; a status other than
    SGo is not go), joined in HFOW (any CW, not stk, pgo, flag False).
    RXF/RHF3/RHF2/RHF1/ROUNDHF: the SGot round at a hit with flag False is
    RRX (lcw2's EGOT and RGOTW, place's go from the hit, AQ1W, STEPR in
    the hit view, the measure down by hB as lcr2's RG3); ROUNDH: the same
    from CRI (hitr True, hflr False). The rounds: RO2 = RD (as RO's) or RT
    (stopped before a hit whose flag hflr is True, CRI there);
    ROUNDSY2/ROUNDSX2/ROUNDSF2/ROUNDSB2/ROUNDS2/CHAIN2 as lcr2's with the
    flag-False hit taken as a round. So RH is narrowed to RT: only the
    flag-True round (2) is left. VR vs VC for (2): a bridge VR -> VC is
    false (VR allows Sx = 0, VC's VN needs 0 < Sx; VR has none of VN's
    2^32 bounds hX2 / hE2 / hS2, the key bound hK2 or EV), so VR must be
    strengthened with VC's facts. But VC (lrg) itself stops at VF (a view
    whose spec_go does not run: no key in it, or empty past the input):
    its rest has no facts, while the chain goes on past an SNone view
    (lcr2's RN), so a flag-True hit after a keyless view in the middle of
    the input has no VC facts. First, then: lrg's VF must carry the rest's
    VC when the batch goes on (lvw2's VCB builds VF without rec, since
    OKP's p2 < size comes from the key), then VR's RN / RG carry vd2's
    fields and VN's facts, a lemma VR -> VC, and (2) as planned.
    **Step 6 (c), part 3 (xpb 40; lvr in root PROOF-PAR6).** VF carries
    the rest. p2 < size does NOT hold for every view of a batch: run.bend's
    nreg counts regions from the input's size, not from the batch's start,
    so the last batch's views run past the input (size 10 cs, K = 4:
    batches at 0, 4 cs, 8 cs; the last has views at 8 cs, 9 cs, 10 cs,
    11 cs, the last two with vw_n = 0, read as 0 bytes, run.bend's want).
    Such a view is empty, keyless, and so is every view after it. So lrg's
    VC has four cases (gen_lrg.py): VE; VF (a keyless view in the input,
    pv: the views after it relative to it, as the chain moves into it at
    lcr2's RN); VZ (a keyless view skipped, pv relative to the view before
    it, as lcr2's RZ: the chain does not move into an empty view); VN.
    BLD stops at VF and VZ alike (EM). lvw2: VCB / VC1.c split a keyless
    view on p2 < size (VFR.c: VF with VCB's rest, else VZ with VCP's);
    VCP: views past the input, each a VZ (VZP: vw_n = 0, OKF: no key),
    needing only that their starts do not wrap: hw, p + |ks| cs < 2^32
    (NWK, HWT, PNX). The source of hw is the batch layout: lbt2's HWB, at
    the read p = P3 + j cs with L reads left (j + 1 + L = nreg), p + L cs <
    P3 + nreg cs <= P3 + S + C (lbt's NR.c), below S + 3 (S + C) (PBB) and
    so below 2^32 (NW's hW). lvw5's BVC takes hw for its k views (KYL:
    |kys(k, ..)| = k; lvw3's KYN is KYL). lcr2's VR (gen_lcr2.py; gen_lhf.py
    follows) gains indices Pv, Q6, e32 (lrg's P, Q6, e32, threaded through
    CRI and every round lemma), RN / RG carry their Vd's fields (ok2, k2,
    vs2, hvd: vd2 == Vd{I + Sx, ..}) and vx: OX(ok2, ..), lrg's VN facts
    (VX: hP1, hX2, hK2, hE2, hS2, ev2, h6, hEd) when the view's spec_go
    runs; RZ carries its Vd with ok False. lvr.bend: VRC, VR -> VC (RE ->
    VE, RZ -> VZ, RN / RG -> VN if ok2, else VF; sw = inb2 - base with
    lcw2's hs / hib, SUBN, HI2; indices erased, I and base as live copies).
    So a flag-True hit in any view gets lrg's VC of the views after it from
    the VR that CRI carries. Left for (2): the flag-True round itself:
    FRN / FRC (lws) need RM's records at the hit (Ws.INV at the region's
    start, hpd, hT, hBz, hIB, htl, hob, hD, hout, gz, hbn, hck: the chain's
    RI at AMem with the snapshot at a block head, not last, from place's
    at && go: not proved anywhere yet), then FIRST (lrun4) over the run
    BLD builds from VRC's VC, the views left rvt(r) with VR walked along
    the run's views (each RN / RG), and CRI at the run's end (HY at the
    last region's view and its stop, stk / nfc of the chain the run leaves,
    son = True); then (3), RO always RD.
    **Step 6 (c), part 2, (2) begun (xpb 41; lht in root PROOF-PAR6).**
    lht.bend (handwritten): RMK, the missing link: the chain's RI at
    AMem{seen} with place's at && go (hdm(amem(at), ph) && !last, isgo(st))
    gives RM's records (RMH) with the snapshot SH{r, oN, fs, ps, False},
    KL (SHS / SHK: hdf(sph s) && !slast s forces SH not last). SGK / SGT:
    a region spec_go found is at key 8 inb + k and its view runs (sx_if /
    sx_fit / sx_of). QCS: not stk and 8 bp < 2^32 give ck_q + cnt = 8 bp;
    HBK: at a hit (pq == 8 inb + k2) with rinv, P <= N and the view's end
    below 2^32 (VX's hE2), HB3 = hX, hQC, hbn (k2 >> 3 < N, VX's hK2, as
    ck_b < N via lkey2's KEYH: k2 = ck_q). RFF / HRN / HRC: rfl True gives
    lful3's hr (not cut: okb && pos <= hist; cut: okb && hist <= hist), so
    hck. HTD: ch_hit True at the flag True as HTO (HTN: HT.n's T0, TW and
    ch_res / HTC: HT.c's), with eg and hck. HTI (CI case, lswp2's Cs
    fields): CI + pat + pgo + rfl -> HTW = RMH's records, the chain at its
    head (ec) and HTO. Left: the CJ case (CJ's RI over packr(e, os) gives
    RMH by RMK, but ch_hit goes through lhy's HT.y on window y); FRN / FRC
    from HTW + HB3 (EV / VC from VR); FIRST; VR walked; CRI son True.
    To check for FRN / FRC: their lrg RN has out index rev_onto(J, []) ++
    out (lcut's junk J first), not CRI's out; if so the run's CW / CRI at
    its end must strip that prefix.
    **Step 6 (c), part 2, (2) continued (xpb 42; lhj in root PROOF-PAR6).**
    The output index: yes, lrg's RN from FRN / FRC (lrun4's FRR, lrs3's
    FRJ, lok2's MTSO, lmt1's MTW) has out' = rev_onto(J, []) ++ out and
    done' = rev_onto(J, []) ++ done, W0 = os ++ J (FRC: J = WJ of length
    Q - Q, not syntactically []); FIRST's CF and RCX's CW carry out'. The
    run's end cannot strip J: the program's pos counts J (win_copy sets
    pos = hist), so after a short run J can still sit in the window os
    (CJ needs pos = |os| and BA over os), and un-junking RI / INV would be
    a deflate-level lemma. Design: carry the junk in the indices instead.
    At the hit, CRI after the run is over out'' = rev_onto(J, []) ++ out
    and Wb'' = Wb ++ J (G = [] whenever J is not empty, lmt1's GNIL), with
    FIRST's bi0 / OUP from the CI's / CJ's OUP by appending J (OU(oc, W ++
    J, Wb ++ J) from OU(oc, W, Wb); SFX(rev(out) ++ J, W ++ J) from
    SFX(rev(out), W)). The round lemmas are parametric in out / Wb already;
    the whole-chain lemma relates the final (out, Wb) to the start's by
    out' = rev_onto(Jall, []) ++ out, Wb' = Wb ++ Jall, and the final strip
    is a list lemma (SFX(rev(out) ++ J, P ++ Wb ++ J) iff SFX(rev(out), P ++
    Wb)). The CJ hit: lhj.bend (gen_lhj.py). TAI: toArr is one to one (un,
    UNT); BAT / BAC: y holds b if it holds a and some t holds both, |a| =
    |b|; EWZ / EWO / EZP / ECJ: RMK on CJ's RI (window packr(e, os)) gives
    RMH with its own os2, pos2 and ezz, so packr(e, os) = packr(e, os2)
    (TAI), zps = pos2, and the chain is at RM's head with window y; HOB /
    BAY: y holds os2 (lmove's BAP on both, BAT). HTY: HTW's analogue (RMH's
    records, y, ey, h2y, hyy, hOy, hby: BA(ey, y, os2), CJ's OUP hu, hem, ec,
    eg = cut, T0 / hT0 / eq from lhy's HT.y on y, hck from lht's HRC).
    HTJ2 / HTY2 / HTJ1 / HTJ0 / HTJC (CJ's fields, lcw1's Cj data) / HTJ
    (any c = chj(cj)). Left: FRN / FRC from HTW / HTY + HB3 (FRC for HTY,
    hoP from eg by lful3's CUTL), EV / VC from VR (lvr's VRC), FIRST with
    the junk-indexed bi0, VR walked to rvt(r), CRI with son = True; then
    (3) RO always RD and the whole-chain lemma with the junk relation.
    **Step 6 (c), part 2, (2) continued (xpb 43; ljk in root PROOF-PAR7).**
    Junk check (from chain.bend): win_copy writes J only into the fresh
    region table window (its bytes [0, 32768 - |os|), the oldest end); the
    chain keeps its own src. At a takeover accept(flush(c), ..): flush puts
    out Oc{src, em, pos - em} (real bytes) and sets em = hist = 32768,
    accept keeps em, rebase / roomy keep em = hist, rb_go cuts only past
    hist: every later Oc{y, em, ..} has em >= 32768, so J is only ever read
    by back-references and never put out. The final strip is therefore
    true and is a list lemma (ljk's UNJ: OU(oc, W2, Wb ++ J) gives W with
    W2 = W ++ J and OU(oc, W, Wb); SFXU: SFX(rev(rev(J) ++ out), W ++ J)
    gives SFX(rev(out), W)). The measure: VR's hB (4 + N2 + |out| < B)
    breaks once out grows by J, so it is now over obn(out, Wb, Q) = |out| +
    (Q - |Wb|) (lcr2's obn, OBW back to |out|; lhf / lvr follow), which a
    hit keeps: JOB (gok False, em <= |os|, |os| + |J| = Q: G = [] gives
    |Wb| + |J| <= Q by JWB, OBJ; G non-empty gives J = [] by LZ0, OBJ0);
    VRT lowers a VR's bound, OBM: Wb growing lowers obn. ljk also has the
    junk-indexed pieces / suffix / OUP (OUJ, SFXJ, OUPJ: OUP(em, oc, rev(J)
    ++ out, J ++ G, Wb ++ J)) and FIRST's bi0 (BIJ: BI(sm0(.. w, pos ..),
    oc, rev(J) ++ out, Wb ++ J, (os ++ J) ++ G)). The pieces are over lplace's
    data list l (oc = ocd(l)), as CJ / lhj have them. Left: FRN / FRC from
    HTW / HTY + HB3, EV / VC from VR, FIRST with BIJ, VR walked to rvt(r),
    CRI with son = True; then (3) RO always RD and the whole-chain lemma.
    **Checker note (mutants).** The stock checker prints an error with its
    expected/observed types and every hypothesis in scope in strong normal
    form (bend.ts err_show, term_snf). A closed U32.to_nat(32768),
    U32.to_nat(C.hist()) or S.p2(15n) normalizes to a unary numeral 32768
    deep, so ANY error in a def with such a hypothesis (even erased, even
    behind a Data-valued def) overflows the stack (term_higher) instead of
    being reported. Measured on one-line probes: {S.p2(15n) == Q},
    {U32.to_nat(32768) == Q}, {U32.to_nat(C.hist()) == Q} overflow;
    {p == 32768 : U32}, {S.p2(e15) == Q} with {e15 == 15n}, Ws.INV(..) and
    lgr's MT/EV (Data types) report normally. So new lemmas take 2^15 as
    p2(e15) (lmt4's Q15 turns it back where a callee needs p2(15n)), the
    window size as a variable word p with U32.to_nat(p) == Q (H32P proves
    it from p == A.pow(e) with no literal), 2^32 as P2(e32) with e32 ==
    32n (ljr1), the history's size as a word hw with C.hist() == hw (lkh's
    ACF). A mutant that changes the
    numeral itself (H32's 32768 -> 32767, or 2^15 -> 2^14) cannot be
    reported by this checker: both sides normalize to deep numerals.
    **Step 6 (c), part 2, (2) continued (xpb 44; lhr, lhu in root
    PROOF-PAR8).** lht's HTW now keeps CI's second component (hem: pos >=
    em, hu: OUP(em, oc, out, G, Wb); HTW takes Wb). lhr: RPN (the reader's
    P <= N from Ws.INV, at eof too: INV.V's bits menc ++ T are >= 128 as T
    is, so whuf's SBD gives 8 + I + P <= |z| + 8 = I + N + 8); FTO(lhs,
    .., vds) = the junk J with obn(rev(J) ++ out, Wb ++ J, Q) = obn(out,
    Wb, Q), the run r: RN<.., rev(J) ++ out, .., vds> and lwin's RCR(lhs,
    .., rev(J) ++ out, Wb ++ J, vsxs(rvt(r))). FTN (not cut: FRN, J =
    WJ(packr(e, os), ..), BIJ over oc) and FTC (cut: FRC, J = WJ(packr(13,
    tk(P, os)), ..), the piece os put out by lround's PUT, BIJ over
    Con{Od{y, em, pos - em}, l}; any window y with BA(ey, y, os), so HTY's
    too) with HB3 from lht's HBK (RPN, stk False, the key at pq), lkey2's
    KEYQ, lrun6's HN, lrun4's FIRST, lwin's RCX; JOB for obn (GKC: |tk| =
    Q gives gok False). FTW / FTJ from HTW / HTY, FTOW from CW (CJD /
    DESCK, then lhj's HTJ / lht's HTI). lhu: ROUNDT, from CRI with hitr
    True and lhf's hflr True: the round is FTO(ch_round(crz(cz, ..)), ..,
    czv(cz)) (lcr2's RG case with ok2 True, VX's facts, lvr's VRC for the
    views after; RHT1/2 as lhf's RHF1/2 with lcw2's EGOT, RGOTW).
    Checker note: OUP(P, Con{Oc{..}, ocd(l)}, ..) against OUP(P, ocd(Con{Od{..},
    l}), ..) at P = U32.to_nat(C.hist()) overflows (the conversion unfolds
    OUP and meets the numeral); lhr's OCU casts it with P a variable. A let
    of a rewrite (+h = (%e : T; x)) cannot be inferred: gen_lhr inlines it.
    Left (step 6): the chain FTO leaves to CRI with son = True: RCR gives
    the view (base = inb, the rest Con{SOn{vs}, ..}, halt False, CW), but
    CRI also needs HY at that view, stk / nfc of the chain and VR over
    rvt(r) at obn(out', Wb', Q), the measure down by B (lhu's RVM: B +
    mesv(B, rvt(r)) <= mesv(B, vds), a run takes the hit view at least,
    proved); lrun3's
    CF does not yet tie its existentials to r's last view (gen_lrg.py's
    CE / CF would carry them). Then (3): ROUNDS with RO always RD and the
    whole-chain lemma with the junk relation, the final strip by ljk's UNJ
    / SFXU.
    **Step 6 (c), part 2, (2) and (3) (xpb 45; lstk, lhv, lrd in root
    PROOF-PAR9).** gen_lrg.py's CE / CF now carry the run's last region
    (index lh = lrun1's rlh(r): Hr{x, I, N, n, d, ks, ms, n, inb, eof, vs,
    kk} of the run's last view, with its ks, ms, kk and hlh), lwin's RCR
    takes it (+lh) and adds x, ks, ms, kk, hlh and stk = xstk(nx(x)), nfc
    True of the chain the run leaves (lstk: xstk, rstk, CXS / CXN through
    RMF / NMF / FRK / FRN), FTO's RCR is at rlh(r). lhv: LV(h, vt, ..) =
    HY at h's view, 4 + N + ob < B, the reader not mid-byte (bstkw) and VR
    over vt; VH / VW: VR over a run's views gives LV at its last region
    (per-field VE.* transport of HY; VW goes through the indexed type
    LVB so the checker compares indices, not LV's HY); HTF / ROUNDHT: from
    CRI with hitr and hflr True (lhu's ROUNDT), the round gives CRI with
    son = True at obn(out', Wb', Q) for the run's junk, the measure down
    (lhu's RVM). lrd: RO3 (always RD: the junk J, the state after, its
    CRI at rev(J) ++ out / Wb ++ J, the measure not up, and down unless
    nr / fin), ROUNDS3 by induction on k over all four round kinds and
    both hits, CHAIN3 for C.chain, STRIP (OUP at the junk -> pieces over
    Wb and a suffix of out, by ljk's UNJ / SFXU).
    **Open (step 11 must discharge it): VR's hxk.** stk False of the chain
    a run leaves is not derivable from the facts VR had: the reader
    BR(srd s) of a view has no bound rcnt <= 8 * rpos (nothing says the
    region's reader never steps back). VR's RG case now carries hxk:
    sxk(vsx(z, vd, ml, e0)) == False (the view's SGot reader is not
    mid-byte); the initial VR (step 11) has to prove it for every view
    run.bend gives, or a region-level reader-monotonicity lemma (through
    lreg / lgr / lmb / lspec) has to replace it. `par_rejects` is not
    stated; the member-floor item stays open.
    **Step 11's start is not a CRI state (xpb 46).** run.bend's first
    chain call has xs = [] and ch_round at Nil keeps the chain, so the
    first batch meets C.start's chain Ch{Rr.start(Array.new(U32, 0n, 0),
    0, False, e), 0, []}: N = 0, eof = False, base = 0, and son False
    (crz's rest must be vsxs of the batch's views, no SOn). Two of CRI's
    fields are False there for every input whose first view is RN / RG:
    dn(place(c, 0), stop) (place's at is False, AFirst not being AMem;
    go is True, RGo) and VR's hr (Bool.or(False, not(0 < 3 + Sx +
    1024))). So the first round needs its own lemma rather than CRI at
    the start: the start swapped into the first view, C.swap(start, A1,
    n1, inb1 - 0, eof1), is a fresh reader at AFirst on that view (P = 0,
    G = [], done = [], orest = out, CH(K, True, drop(z, I1), out)), which
    gives lcw2's SWW with no HQ (bp = bc = inb1 - base = 0); lcw2's
    post-swap parts (RNONE3 / RGOT3 take SWW) then give CRI after round
    1, but they are stated over a pre-swap chw(w, ..) with the old view's
    HY, which the start chain (depth 0, N = 0) has not: they need a form
    over any pre-swap chain. hxk is still carried, not derived (the
    region-level route through lreg / lgr / lmb / lspec is not built).
    Checker notes: a transport whose motive must unfold to reach HY (e.g.
    a HYV(_, ..) that reduces to Lp.HY) overflows (HY holds
    Arr.C4.Nat.up(32n, 1n)): transport per field with declared reduced
    types; LV(Hr{..}) against LV(rlh(RS{..})) overflows too (both sides
    unfold to HY) unless wrapped in an indexed type; a match must take s
    before k when k's type mentions s; a let of a rewrite cannot be
    inferred (inline it); statement-form rewrites over C.Cr fields failed
    with no message: an Equal.trans / Equal.cong chain works.
    **xpb 47: the first round (lfst, gen_lfst.py; root PROOF-PAR10).**
    The rounds' lemmas after the swap (lcw2 RNONE3 / RGOT3, lcr2 RN2-3 /
    RG2-3, lhf RXF / RHF2-3, lhu RHT2) never use the chain before the
    swap but through C.swap(chw(w, ..), ..), nor a fact of the view
    before: gen_lfst.py copies them as NAME0 with that chain read as the
    start sch(e) and those facts dropped; lcw2's RNONEW / RGOTW become
    FNONE / FGOT (ENONE + RNONE30 / RGOT30 over SWS), and the dispatch
    from a view record (lcr2 ROUNDZ / RN1 / RG1 / ROUNDG, lhf RHF1 /
    ROUNDHF, lhu RHT1 / RTS / RTK) is copied with the old view's G read as
    [] and three first-view facts added: hz0 (to_nat(0 - (inb - base)) =
    0: the swap's bp is 0), hwb0 (OUP(0, [], out, [], Wb): nothing out
    before), hch0 (CH(K, True, drop(z, I + Sx), out): the member from the
    view's first byte decodes to out). SWS: C.swap(sch(e), A, n, dd, eof)
    is lcw2's SWW (j False, m2 = 3 + N - 0, RH at P = 0 with os = done =
    [], orest = out, stk False since bc = 0) from hz0 / hwb0 / hch0. VR
    over a view before the first is taken as given over ANY such view (I0,
    N0, eof0, stop0 free; only base is the chain's): its records give the
    first view's own fields, and lhv's HTF already takes VR over any old
    view. FV(vds, base, K, z, out): hz0 and hch0 of the first view, and
    past an empty one (n = 0) the same of the next. FIRST (one round from
    the start at vds, any h): FK (no view / an empty one: the start kept,
    VR and FV at the rest) or FJ (lhv's RRJ: CRI after it at the junk, mo
    = mesv(B, vds)); the RG case dispatches on hitv / hflv (FRG: RXJ over
    ROUNDG0 / ROUNDHF0, or HTF over RTK0). FROUNDS(k, vds, ..): ch_rounds
    k from Cr{sch(e), base, vsxs(z, vds, ml, e0), False}: FS (kept, at
    some vt) or FD (vt1 the views at the swapping round, its J / cz2 / h2,
    eq: ch_rounds(k, ..) == ch_rounds(p, crz(cz2, .., h2)), ro: lrd's RO3
    of ROUNDS3 for the p rounds left at rev(J) ++ out / Wb ++ J, le / st
    the first round's measure). FCH0: run.bend's first chain call
    (C.chain(k, fuel, [], C.start(e), ..)) is Cr{sch(e), 0, [], False}.
    Left to the caller (step 12): VR over the batch's views and FV for run.bend's first batch (first view at bit 0, base 0,
    I = 0, CH(K, True, z, out) the member law), and the chain call's xs =
    vsxs(z, vds, ml, e0).
    **xpb 47: the Drive induction's skeleton (ldrv; root PROOF-PAR10).**
    NEXT and FED cannot be parameters as ∀-hypotheses: a function type is
    not Data, so it cannot be a + parameter, and a linear one is used once.
    So they come as their instances along the drive: DO<z, s, out, e, S,
    C> is the draft Drive (xpb34-drive; slice / ask / oc_bytes / going /
    End copied into ldrv, nothing else uses them) whose reads carry fd :
    PB<P, P2, P3, S, C> -> PWP(w, P, P2, P3, S, L, C) -> FR(ask(want(w),
    z), P, P2, P3, S, L, C) (FED's instance, any P, P2, P3, L) and whose
    going steps carry nx : PB<..> -> PZP(p, P, P2, P3, S) ->
    SPP(next(p), P, P2, P3, S, C) (NEXT's). Once NEXT / FED are lemmas, a
    recursion over Drive builds DO (FED also needs its hW bound). IV(s, S,
    C) = Σ P P2 P3, PB × SPP(s, ..); IX = IV or a read's FR not yet
    turned (its kind shows at the next node: IXI / IXO; a batch's last
    read moves the starts by X with lbt's PBS). DWALK: DO + IX at s ->
    DC (the drive with IV at every read and step: each step's bytes come
    from a place with PZP); DSTART: from run.bend's first answer
    next(start(m, tout, k)) with NEXT's instance h0 at P = P2 = P3 = 0
    (lbt2's START: its PZP). Not in the skeleton: BATCHK (xs per lvw3),
    the measure, the chain-level CRI / bytes (lfst, lrd), and the Drive ->
    DO recursion.
    **xpb 47: hxk not derived yet (no counterexample).** It holds by the
    reader's arithmetic: SG.start_at(a, k >> 3, k & 7, ..) starts a region
    at bp = (k >> 3) + 1, bc = 8 - (k & 7), so 8 bp - bc = k >= 0, and no
    reader step lowers 8 bp - bc (a refill adds 8 to both 8 bp and bc;
    takes and aligns lower bc). wstep's INV alone does not give it: GI's VW(rev z,
    |z| + 8, I + rP, rC, rbuf) == menc(m) ++ T bounds rC < 33 but says
    nothing of buffered bits from before the region (only bp < 4 matters).
    Route: (1) a twin of gen_lmseg.py for par/seg.bend's lane segment
    (lgr's SEGM): the reader's view at the end no longer than at the start;
    (2) carry it through the region (lgr.in / gen_lreg.py's MT or a
    parallel induction over gr_of / seg_gr, then lmb, lspec) from
    start_at's (bp, bc); (3) lstk's GSK / NXK turn it into sxk False at
    the RG view. Then gen_lcr2.py drops RG's hxk and its users (lhv's VHG,
    ljk, lvr, lhu RTK, lhf, gen_lfst.py's RGJ, which rebuilds the record
    for HTF) take it from the region facts.
    **xpb 48: hxk derived (VR's hxk dropped).** lmk.bend: mid(r) = 8 rP <
    rC; MONO (a view no longer, both readers at or below E: not mid-byte
    stays), MID0 (rC = 0), MIDR / RKM (aseg's r0 restart reader, j < 8),
    MIDU (as the code's U32s). gen_lmsegl.py -> lmsegl.bend: lseg's SEG on
    lanes with lmseg's RQM (the view at the end no longer than at the
    start) and a lane SAME (stopped lane slices keep the reader). lgr's MT
    gets hxm: [!Lmk.mid(Ws.srd(s))!]: SEGM by MONO over Lml.SEG (rP <= N
    from INV.P), a member's start (lmb: bc 0, MID0), restart snapshots
    (lmt1 MTK, lmt4 MTKP: RKM with lkey's DEC8L), MTV takes it for the
    moved reader (lnx2 MTX: RKV + RKM; lvf2 MTZ: rC 0); the others carry
    it. lxk.bend XAK: lrs's XA (MT's hxm through MIDU, or a member's end:
    bc 0) gives bstkw(xw x) False; lhv's VWB takes it from the run's
    records (xa) into VH / VHG, so VR's RG has no hxk (lcr2, lfst, lhf,
    lhu, ljk, lvr).
    **xpb 49: VR's view at the round's stop (fixed) and three findings.**
    (a) Fixed (generators gen_lcr2/lhu/lhv/lfst/lhr, lvr): VR's RN / RG
    `hvd` and lhr's view records put the round's stop (the Vw's stop, the
    Vd's `vs`) in the Vd's `stop` slot, so with hsx / hsg VR forced vs ==
    stop, false for every batch view but the last (vs = (p + cs) << 3, stop
    = vss << 3): VR was empty for real batches. Now `Vd{.., eof2, stop2,
    vs2}`; lhr's FRN / FRC take the two in their own places. (b) lvb.bend
    (root PROOF-PAR11): the facts VR's RN / RG take of two consecutive
    batch views p, p + cs in the input: hs (HSX), hib (HIB), hst (HST: vvs
    = (p + cs) << 3), hSN (HSN), hr (HR: look >= 1027), he (HEO, lview's
    EOK); hN is lvw0's HNV. (c) **Blocker (owner)**: run.bend runs the chain
    at `lim() = pl_lim(1 + E0)` = 2^20 - 16 but its regions decode at e = E0
    (pl_lim(E0) = 2^19 - 16). VR's vx (OX -> lgr's EV.hlE: pl_lim(e0) ==
    lim) and lhr's FTN / FTC (RCX's / FIRST's lc := lim) use one lim for
    both, so a VR with a keyed view is empty at run.bend's lim. Either
    run.bend's `lim()` becomes `(U32.shln(4, C.E0()) - 16 : U32)`
    (program), or lcr2 / lhr / lhu / lhv / lfst / lrd split the chain's lc
    from the regions' lim as lrun2-4 do (proof; RI(lim) -> RI(lc >= lim)
    through gs4's sok / RA). (d) VX's hP1 (0 < Sx) cannot hold at FIRST /
    FROUNDS's head: the first view starts at base (FV's hz0), so Sx = 0.
    Only VRC (tails) uses hP1; fix (proof): a VR index hd : Bool with hP1 :
    or(hd, 0 < Sx), RN / RG's pv at hd = False, FIRST / FROUNDS at any hd.
    (e) HY's `2 + v < 31` gives N + base < 2^28, but the draft laws' hz
    allows |z| < 2^29: views past 2^28 - N get no HY. Likely fix (proof,
    not tried): lplace's SH3 / ADV8 at `2 + v < 32` (x << 3 does not wrap
    for x < 2^29).
    **xpb 50: (c), (d), (e) fixed (proof only).** (c) The chain's lc is
    split from the regions' lim: lcr2's VX has ev2 at `C.pl_lim(e0)` and
    hLL `U32.is_lt(lim, C.pl_lim(e0)) == False` (lim the chain's); lhr's
    region terms (EV, VC, FRN / FRC, HN, FIRST, the run's rvt / rlh) are at
    pl_lim(e0), the chain's (HY, OW, ch_hit / ch_res, RCR) at lim; lhv's
    RN at pl_lim(e0). lwin's W2-W4 / RCX take the run at the regions' lim
    and give CW / RCR at the chain's lc (hll: lim <= lc), moving the end
    reader through llc.bend's RIL. **RI(lim) -> RI(lc) is false in
    general**: sok's RFull case `wfull(lim, zz)` = isfull && lim < pos +
    258 breaks at a larger lc (pos within 258 of lim); RIL holds at RGo
    only (sok True, OW monotone), which is the status the chain takes the
    reader at (W4). A probe (not kept) builds VX at run.bend's `Rn.lim()`,
    e0 = E0, hd True, Sx = 0, hLL by `{==}`. (d) VR has an index hd (after
    B): VX's hP1 is `or(hd, 0 < Sx)`, RZ's pv at hd, RN / RG's pv and vx's
    views after at False; lvr's VRC at False; lfst's FIRST / FROUNDS /
    FRG (and the RTK0 copy) and lhv's VH / VWT / VWB / VW / HTF (hd0) at
    any hd. (e) lplace's P2LE / IX0W (Eb.ix0 at e < 32), SH3 / ADV2 / ADV8
    / STOPQ / HY / .. at `2 + v < 32` (lhq's ARG): N + base < 2^29, the
    draft laws' hz; no law change.
    **xpb 51: NEXT / FED proved; the Drive walk over par/drive.bend.**
    The owner approved run.bend's `fuel_of` as `Nat.add(8n,
    Nat.mul(U32.to_nat(cf_size(cf)), 65538n))` (same value; compiled
    pgunzip agrees with gzip -dc before and after, same speed). With it
    xpb 35's NEXT / FED0 / FED2 / FED check on the stock checker as written
    (lbt2). par/drive.bend is the approved draft (xpb34-drive, verbatim);
    ldrv now walks a Dv.Drive directly (no DO instances): FEDA is FED at
    the view the drive reads (w matched so want / ask reduce), RDX / STX
    turn IV by FEDA / NEXT, DWALK: Drive + IX -> DC, DSTART from Dv.begin
    (NEXT over START at P = P2 = P3 = 0), given FED's hW (4 S + 3 C < 2^32
    + 1, S = |z|). Left for par_complete / par_ends: BATCHK (xs per lvw3)
    and the chain-level CRI / bytes along DC (lfst's FROUNDS for the first
    batch, lrd's ROUNDS3 after; oc_bytes vs OUP / STRIP), the VR builder
    over a batch's views (lvw2 VCB + lvb + HY per view), and the measure
    (lbt's mu, reads left, rounds) for par_ends.
    **xpb 52: the VR builder (lvq.bend, root PROOF-PAR12).** run.bend's
    views as lcr2's VR: VRW builds one view p2 in the input after a view
    (I, N, eof, base, stop) from the step's facts (hs ... he, hP1, hS2:
    the caller's) and the view's own (HYE: HY from lgr's EV + lround's CF;
    HTV: vvs >= 8 p2, the 2^32 - 1 case by MXL over u64's A32; NZV, HEV,
    HBV, HBW; VXB.c: VX when the key is in the view); what its spec_go
    gives comes from lvk's SPGV through KD (Data: SNone of its view, or
    SGot at 8 inb + k with ok), since a VR-valued def cannot match SPGV's
    runtime pair itself. VRB walks a batch after a view p in the input
    (VRB1.c: VRW with lvb's facts, or RZ and VRZ past the input), VRH
    from the batch's first view p0 at the head (Sx = 0: the view before
    is p0 itself, base p0, stop 8 p0; HR0, EOK0, HS0). The batch facts
    are hypotheses: cs > 0, cs + look no wrap, look >= 1027, d < 29,
    cs + look + 15 < Bd(d), 8(cs + cs + look) + 64 < 2^32, |z| + cs <
    2^32, 8|z| < 2^32, |z| < 2^v with 2 + v < 32 (v = 29 from the laws'
    hz), 4 + (cs + look) + ob < B, the chain's lim >= pl_lim(17) and CF.
    lvq2.bend (root PROOF-PAR13): FB1, the first batch's k rounds on a
    fresh chain (lfst's FO) by FROUNDS over VRH at p0 = 0 (base 0, stop 0)
    and FVB (FV from the member's CH; the first view is not empty, NZV).
    Next: connect FB1 to DC's first batch (BATCHK); for later batches the
    chain sits at the previous batch's last view in the input and the next
    batch's first view is that view + cs_old (lvb's facts for two views
    of different cs, then VRB), into lrd's ROUNDS3.
    **xpb 53: the batches a drive reads (lrq.bend, root PROOF-PAR14).**
    Dv.slice at want's (p, n) is lvw1's vwa(z, p, n, 17) (SLV; n = 0 reads
    from 0, SL0), so a batch's reads build lvw3's rtq over bps(nreg, cs,
    p3) (PWQ: got onto the reads to come), and at its last read run_b's tree
    is TQ's TB and the batch decoded before is BATCHK's vsxs(bvs(kys(nreg,
    ..))) (DEC, XQ's XB). The start's record: no batch (XN) and a dummy
    region (TD) whose decode the chain gets first (XD; kept behind a
    variable, never evaluated). NEXTQ / FEDQ / STARTQ keep the facts
    (PZQ / PWQ / SPQ) over every step and read; QWALK / QSTART: a Dv.Drive
    with them at every node (DQ, beside ldrv's DC). Checker lessons:
    `+x = ...` lets need a Data type (List<C.Rt>, C.Rg: inline them);
    an untyped `+h = (%e : ..; ..)` let ending in a closed Bd(17n) bound
    overflowed the stack (inlined: checks). **Gap for later batches**
    (task 2): lrd's RO3 / lcr2's RRX / lhv's ROUNDHT give "some cz2 with
    CRI" after a batch's rounds but do not say which view the chain sits
    on (at the batch's end vds = [], VR is RE, HY does not pin stop), so
    VRW's step facts for the next batch (stop = 8 p_next, ...) cannot be
    derived; they need RRX / RO3 (gen_lcr2 / gen_lhf / gen_lhv / lrd) to
    carry the chain's view (I, N, eof, base, stop) out, a proof-only
    change. Next: the dummy batch's chain call (no output, chain
    unchanged), FB1 at the first real batch over DQ, then the gap.
    **xpb 54: the gap closed (lcr2's Tq; lce, ld0, root PROOF-PAR15).**
    lcr2's VR has one more index, `Tq: Vq` (Vq{I, N, eof, base, stop}):
    the view the chain is at once every view of vds is gone; RE carries
    `Vq{I, N, eof, base, stop} == Tq`, RZ/RN/RG pass it to the rest. CRI,
    RRX, RR, RO3, FO, HRT, RRJ, LV take Tq after B (generators gen_lcr2,
    gen_lhf, gen_lhu, gen_lhv, gen_lfst; ljk, lvr by hand); hits need no
    work, Tq rides along VR. lvq sets it: VRZ Tq = the view before; VRB
    `lvt(ks, p)` (vqv: run.bend's view at p as lcr2's Vq; the last view
    of the batch in the input, vqp on `p + cs < size`), VRH `lvh(ks, p0)`;
    FB1's FO is at `lvh(ks, 0)`. lce END: a state with CRI and rest
    `rst(son, stop, vsxs(vds)) = []` is at Tq (son = False, vds = [], VR
    = RE), so after a batch's ROUNDS3 that empties it the chain sits on
    lvt / lvh's view. ld0: CH0 / RUN0, the chain through no regions (the
    start's batch) is the chain unchanged. Checker lesson: VR types whose
    Tq differs only by unfolding (lvt(Con{k, t}, p) against VRB1.c's
    vqp(..)) overflowed the stack when compared inside the VR; an explicit
    `%Equal.sym(Lcr2.Vq, goal, inner, {==}) : VR<.., _>;` cast checks.
    Next: lvt / lvh's value at the next batch's start (stop = 8 p_next when
    the last view is not the input's last; else every view is RZ), FB1
    over DQ, later batches.
    **xpb 55: the next batch (lvn, lnb; roots PROOF-PAR16, PAR17).** lvn: `pk(ks,
    cs, p)` = the start after a batch's views from p (p + (|ks| + 1) cs);
    LVT: lvt(ks, p) is vqv at some q in the input with `pk = q + cs` (LA:
    pk in the input, no wrap) or pk past the input (LB; PKG: pk >= p);
    NV<T, size, look, p4> between batches: NA (T = vqv(cs0, q), p4 = q +
    cs0 < size, CR<cs0>) or NB (p4 >= size). VRN: the next batch's views
    (cs) at p4 = q + cs0 as VR from the old view (lvb's hs/hib/hst/hSN/hr
    at cs0; HNV2/HEO2/HS2X mix cs0 and cs; HC3X: 8 (cs0 + cs + look) + 64 <
    2^32 from two CR), Tq = lvh(ks, p4); VRZ0: p4 past the input, every
    view RZ, Tq = the view before. NXV: either case, VR at some T1 and NV
    at T1 for pk. look stays a variable (`look == 130048`): closed 130048
    in these types overflowed the stack. lnb: CRIS (CRI with no views ->
    the next views' VR, same Cz), NXB: END + CHAIN3 with the views' VR from
    a function `nxv` (NXV fits it, NVt = NV at pk; checked by a probe) and
    any NVt: lnb does not import lvn, as one root over both closures took
    487 s on a slow node. Checker lesson: a rewrite whose motive
    matched on a Vq (`VRQ(.., vqv(..), ..)`) and Equal.cong over field
    projections inside a rewrite overflowed; per-field equalities as their
    own defs (EQI..EQS, concrete types) then five rewrites check.
    Next: the run's batch sequence (start's dummy batch via RUN0, then FB1,
    then NXB per batch) over DQ, linking a batch's last read to the next
    start (p2 = p + nreg cs: not in lrq's XQ/TQ yet).
    **xpb 56: the batch's end recorded; emptying; dummy batch (lrq, lemp,
    lbnd; roots PROOF-PAR14, PAR18, PAR19).** lrq: `bnd(n, cs, p)` = p + n
    cs (U32 steps); XQ and TQ carry the next batch's start p2 = bnd(nreg,
    cs, p) (XB/TB's he; XN/XD/TD: p2 = 0), PWQ the reads left as
    `bnd(1 + left, cs, p) == bnd(nreg, cs, q3)`, kept by ASKDQ/FED1Q/FED0Q.
    lbnd: PKB `pk(ks, cs, p) == bnd(1 + |ks|, cs, p)` (with lvw2's KYL:
    lvn's pk after a batch's keys is lrq's p2); DT0/DC0: the start's dummy
    region decodes to one empty SNone view and run over it is the chain
    unchanged (both by conversion, 5 s). lemp: EMP, CRI of a Cz whose
    chain holds pieces l over Wb is CRI of the same Cz with none (w0) over
    some W2 with OU(ocd(l), W2, Wb): what run.bend's outs leaves; VR moves
    to the smaller bound obn(out, W2, Q) (VROB, OUL |Wb| <= |W2|, OBL).
    Checker lessons: a match on a binder (j) after matching a later one
    (cri) is refused, and a subfield (x of w) counts as w's position, so
    match x, then j, then cri; a call can't be a match scrutinee (EMPF
    takes the CIE/CJE result as a parameter). Next: the run invariant at
    Pz over DQ (fresh / dummy via DC0 / FB1 / NXB with EMP after each
    step, NV at Bt.p from NXV + PKB; rest Con via CHAIN3), in a root that
    keeps lvn and lnb apart (the combining file imports both: measure).
    **xpb 57: the run invariant, a step inside a batch (lrz, lrz2; roots
    PROOF-PAR20, PAR21).** lrz: PZI / PWI / SPI / NXI, the invariant at
    run.bend's Pz, Pw, Sp, Nx along a drive: GF (look, size = |z|, 0 <
    size) and RQ: QA (the start), QB (the dummy region's batch next, xs =
    dec(t0)), QC (first batch next, XBF xs at p..p2, TBF t at p2..p3), QD
    (the chain running: lcr2's CRI at junk Jall over Wt ++ Jall, rest =
    rst(son, stop, vsxs(vds)), NV at p, XBF, TBF; the view depth d free:
    RD does not record it). Proved: STEPD, next at rest Con (EQRUN: run =
    chain; lrd's CHAIN3; NRM folds the junk), then MOREW/MOREX: outs
    (lemp's EMP as EMPW, OUJ: pieces over Wt ++ J are pieces over Wt) and
    the Nx at QD again; TB3: a batch's last read gives TBF for the new
    tree (lrq's PWQ); DECB: TBF t gives XBF for dec(t). FINI (the end's
    facts) is still Unit. lrz2: NXBd = lnb's NXB at any depth d, ENDZ (CRI
    with rest [] is CRI at son False, vds []). Costs: PAR20 340 s (lrz's
    closure: lrq, lvn, lemp, lrd), so the batch-end file must not import
    lrz with lnb/lvq2/lfst: pass functions (as NXB does). Measured: one
    file over lnb + lvn + lrq + lvq2 + lfst + lemp + ld0 + lbnd: 341 s.
    Next: the batch end (rest Nil): turn0 -> go -> asked (nreg >= 1) ->
    PWI; at the last read run_b: ENDZ, NXV (NV at p, kys = Con by KYL,
    pk = p2 by PKB + XBF.he), B re-chosen (obn grows with out: VR at RE
    holds at any B), NXBd, EMPW; QA -> QB (RUN0), QB -> QC (DC0, DECB), QC
    -> QD (FB1, FD case only: first batch views nonempty); last's status
    (NB strengthened in lvn, dn) for FINI; the walk over DQ.
    **xpb 58: a batch's end (lbe, lfc; roots PROOF-PAR22, PAR23).** lbe:
    the reads keep the invariant (rest []): NEXTNI (next at a batch
    starting below size: turn0 -> TURNI -> GOI -> ASKI, nreg >= 1 by
    NR.lo), FED1I (a read with reads left). The last read's run_b: FED0D
    from QD (XBF's kys is a Con: KYL + KYH; ENDZ; CRIB: CRI with nothing
    left holds at any B, so B is chosen anew as 1 + |cs + look| + 4 + obn;
    HW: p + nreg cs < 2^32 from p < size; lrz2's NXBd with lvn's NXV
    (NVS / NVW: NV inside a Sigma, as a `Vq -> Data` argument cannot be a
    lambda whose body is NV<..>); pk t0 = p2 by PKB + XBF.he; BEW / BEX:
    lrz's EMPW, the regions found taken apart, QD one batch on with DECB
    and the new TBF), FED0A (QA -> QB: RUN0), FED0B (QB -> QC: DC0,
    DECB). lfc: FED0C (QC -> QD): FRD is lfst's FROUNDS with rounds left
    and a nonempty first view, FD only (RE / RZ impossible: lvq's NZV);
    FB1D is lvq2's FB1 over it; NV from lvn's LVT + NVQ; it needs ch:
    R4.CH(K, True, z, out) (MSOUND's member fact, task 6). FED0I: the last
    read in any phase (QA..QD) given tb3 (lrz's TB3 from lrq's PWQ), hP (p
    < size, lbt2's PWP) and ch. Generators gen_lbe.py, gen_lfc.py (lfc
    copies FROUNDS' RN / RG cases and FB1); gen_lfst.py now writes FJ (FD
    alone) and FOJD, FOJ wraps it (a copy of FOJ cost ~150 s). Costs: a file over lrz +
    lrz2 + lbnd + lvq2 346 s; with ldrv + lbt2 + lrq too 492 s (gate: PAR22
    343-354 s, PAR23 364 s), so the walk
    (SPI with lbt2's SPP and lrq's SPQ over DQ) needs its facts split.
    **xpb 59: the end's chain side (lfi, lfi2; root PROOF-PAR24).** lvn's
    NB / LB now carry the view's q and cs0 with Tq == vqv(size, look,
    cs0, q), q < size, q + cs0 not wrapping and q + cs0 >= size (so the
    last view is eof with stop 2^32 - 1). lrz's FINI is stated: st ==
    RDone, the step's pieces l (xs == reverse(ocd l)) and the bytes Wt2
    written after them with OU(ocd l, Wt2, Wt) and Wt2 == onto(out). lfi
    (gen_lfi.py, from gq8's SD cases): DA, a reader at RDone (KOk, eof)
    has its window os at at_byte with |os| <= lim and os ++ G == onto(out)
    (DNO). lfi2: PQL (a bit position (bp + base) 8 - bc with bp <= N, N +
    base < 2^v, 2 + v < 32, not stk, is below the last word; 2^32 as
    P2(1 + e31) with e31 == 31 so the checker never sees it closed), RGOX
    (RGo with dn at that stop: DNA + AF.RM + PQL), LDI: run.bend's last at
    a chain with CI, dn at the last view, nfc, not stk, K ok, eof: RDone
    and GL (the window past em put out by lround's PUT, bytes written ==
    onto(OUT)). Next: the end step from QD with size <= bp (NEXTNI's
    True side): NV is NB (NA's h4 contradicts size <= p), Tq's stop and
    eof, ENDZ / lce's END for dn and the view, the junk stripped (OUJ,
    ljk's ORJ / RCAN / UNJ: OUT = rev Jall ++ out, Wb = Wt ++ Jall), and
    QA..QC at the end ruled out (or shown to reach RDone) by GF.
    **xpb 60: the end step (lnd; root PROOF-PAR25).** ENDQ: run.bend's
    next at a decoder with rest [] and size <= p gives SPI, i.e. FINI
    (RDone, the step's pieces, bytes written == onto(out)). QA..QC have
    p = 0 < size (GF): ZB. QD: NV is NB (NA's p < size: NAX); lce's END
    puts the chain's view at Tq = vqv(size, look, cs0, q), so eof (EOFT:
    vlf(size, q) <= cs0 <= cs0 + look, by LFL from q + cs0 >= size) and
    stop = 2^32 - 1 (VVM; HMX: 1 + stop = P2(1 + e31), lvq's UMX / u64's
    A32); lrz2's ENDZ gives CRI at son False, vds []; its dn (ORF), nfc,
    not stk and CW go to lfi2's LDI when CI (COCW: the chain's pieces are
    lemp's wl(w)); CJ is going (RGo) and ENDJ / RGOXJ refute it at that
    stop as RGOX does (the window o of the chain vs the packed one of RI
    apart). The junk: lrz's OUJ, ljk's ORJ / RCAN (FINJ, FING). The
    empty input never reaches next's end: GF has 0 < size, the walk's
    start is the caller's. **Obstacle for the walk (task 4)**: SPI, ldrv's
    IV and lrq's SPQ are each kept by lemmas that match the runtime Pw / Pz
    (FEDA / FEDQ / FED1I-FED0I, NEXT / NEXTQ / NEXTNI-ENDQ-STEPD) and,
    at a batch's last read or a step inside a batch, run_b's / run's
    result (lbt2's NXB, lrq's NXBQ, lrz2's NXBd); those are Type-kind
    (linear: one runtime use per node), so one recursion over a Drive
    cannot call all three. Needed: joint lemmas at each matching point
    (one match, the three facts; the callees after the match taking the
    pieces erased) or VP-style lemmas that give the value back.
    **xpb 61: the joint walk (ljn; root PROOF-PAR26).** Each runtime
    matching point matches once (gen_ljn.py): RDJ (a read: Pw, its Bt and
    Rq; reads left: lbt2's FED1 is the one relevant user of c / xs / t,
    lrq's FED1Q and lbe's FED1I take them erased; the last read: FED0J),
    STJ0 (a step: Pz; rest Con: STC, lbt2 / lrq by one MOREJ over run's
    result, lrz's STEPD at QD, QA..QC refuted by CNIL; rest []: TJ on
    is_le(size, p): LASTJ + lnd's ENDQ, or lbt2's GO + GOQE (lrq's go
    with the record's parts given) + lbe's NEXTNI, SPI moved by `he` from
    next to turn). The last read: lrz's FED0I keeps xs, t and the tree
    read (got) relevant; lbt2 / lrq get run_b's batch and tree as the
    values the phase records (PIN: QA [] / t0, QB dec(t0) / TBF, QC / QD
    XBF / TBF), one NXBJ match of run_b's pair at (X, T) gives NXP and
    NXQ, moved back to (xs, t) by the pins. JWALK: a Drive with IX / IV,
    SPQ and SPI at every node (JC; a step keeps NXI, the next node's bytes
    are W2OF of it); JSTART from Dv.begin (S = |z|, Wt = [], QA; gf:
    lrz's GF at the start's settings, from the top). GL: the global facts
    (ch = MSOUND's member fact, hz, hv / hzv, hLL, hW, ...); hlk from GF's
    look by U32.is_lt (HLK). Checker lessons: a linear variable named in a
    `+` let (even in Equal's type arguments) is used many times: take it
    erased there and pass the relevant value (t3v) with an equation; the
    recursion's decreasing argument (the Drive) must come before any
    argument that changes (Wt, the facts). PAR22's ~505 s was import
    order, not size: a root importing lrz before lbe checks the same
    closure in ~354 s on the same node (PROOF-PAR22 now does); PAR13 the
    same (lvq before lvq2: 344 s vs 503 s on one node). Times look bimodal
    (~345 / ~500 s) with load order; a root near 500 s: try its heavy
    import first.
    Next (task 5): bytes. NXI's OU(ocd l, Wt2, Wt) with xs = reverse(ocd
    l) should give oc_onto(xs, Wt) == Wt2 (so oc_bytes(xs) is the step's
    bytes in order), but OU's arrays y carry only Rs.BA (byte at index ==
    b & 255), not the packed-array facts wget's GU needs for get_bytes
    (Lk.bt: y perfect, ey < 32, bounds) nor that the bytes are below 256:
    OU (lround) needs those, or a separate fact per piece; then the
    prefix invariant for Cut (Wt a suffix-prefix of onto(out)), the
    measure for par_ends, MSOUND's ch, the laws.
    **xpb 62: the bytes (lob, lpre; root PROOF-PAR27).** OU's per-piece
    fact is now lres's OB (perf ey y, 2 + ey < 32, |Y ++ o0| <= Bd(ey),
    BA), built at every PUT (lround RB.M / RB.J, lhr FTC / BIJ, lfi2
    PUTD, lhit1 RCJ.r via HOB, lrg BIRC; the perf / bound facts were
    dropped on the region path BYL / BI before). lob: GG (wget's GU over
    a perfect y with BA over L), PC (a piece's get_bytes puts Y on any
    acc), OUB: OU(oc, W, Wb), W bytes => oc_onto(reverse(oc), Wb) == W.
    lpre: OUS / OPS / CIS / CJS / CWS / CRIS: the output's reverse
    extends the bytes written (CRI's OUP), PZS: at every PZI (QA..QC: Wt
    = []; QD: SFXU strips the junk) SFX(onto(out, []), Wt); SFB: such a
    suffix is bytes when out is; STB: a going step's xs put out after Wt
    give its Wt2 (oc_onto(xs, Wt) == Wt2).
    **xpb 62: what a drive writes (lcomp; root PROOF-PAR26).** JWALK's
    facts carry lpre's suffix (TRI4: SFX(onto(out, []), Wt) beside IX /
    SPQ / SPI; STJX matches the step's Pz once, STJ0 on the rebuilt Pz
    and lpre's PZSB on its parts); JCut keeps it, JLast keeps NXF's FINI
    (the status matched relevant there: a default case does not reduce
    NXI). lcomp: ODX (one recursion over OU: its bytes D, W = D ++ Wb,
    and oc_onto(reverse(oc) ++ xs, acc) = oc_onto(xs, D ++ acc); a linear
    oc cannot feed both ODL and its lemma), OCB (oc_bytes(xs) =
    onto(D, [])), CW over JC returning RB (Dv.Right of onto(Wt, []) ++
    got and is_bytes(Wt): a step's bytes come from the node after it),
    CB: from the start, JC gives Dv.Right<out, got, e> given
    is_bytes(out) (gzwd's GZB). PROOF-PAR27 dropped (PAR26 imports it
    all). Next: par_complete from JSTART + CB: GL (ch = v itself:
    R4.CH(KOk, True, z, out) is G.Gzip<z, out>; the constants via lev's
    P2U / S2U / SUM / LTU; hz / hzv / hW from the law's hz) and GF; then
    par_ends.
    **xpb 62: par_complete's proof (lparc; root PROOF-PAR26).** PCOMP:
    the law's hypotheses and a Drive from Dv.begin give Dv.Right<out,
    got, e> (Lcomp.CB on Ljn.JSTART with GL0 / GF0, and gzwd's GZB).
    GL0's numbers: HZ / Z29 / SZ / HW over a variable E == 32n, SZG /
    HWG over a variable K, CFG over e == 18n and lim == Rn.lim() (C5,
    C6 via lcut's DW, C7 via BDP): closed powers of two (P2(32n), up(32n,
    1n), 32768 + 258) in a goal overflow the checker's stack. Not yet in
    LAWS.bend (waits for par_ends). Next: par_ends.
11. **`lrun`**: batches: the views tile the input, `next` moves on (each batch by
    K * cs >= 64 KiB), so `dec` ends. Uses: 10.
    **xpb 35 (lbt, lbt2; root PROOF-PAR5).** lbt: `nreg` (NR.lo 0 < n,
    NR.k n <= k + 1, NR.c n * cs <= size + cs), batch starts `PB<P, P2,
    P3, S, C>` (P <= P2 <= P3, each step <= S + C; PB0, PBS) and PBB: P < S
    gives P3 + (S + C) < S + 3 (S + C), so with 4 S + 3 C < 2^32 (|z| <
    2^29, C = 2^19: below 2^32, not 2^31 as said above; enough, U32 adds do
    not wrap) no read position wraps. Measure `mu(P, P2, P3, S) = (S - P) +
    (S - P2) + (S - P3)` (truncated): MUS, it falls at each batch's last read
    when P < S and P < P4. lbt2 on run.bend's states: BTP/PZP/NXP (starts of a
    decoder between steps), PWP (a batch's reads: j read, L left, next at
    P3 + j cs, j + 1 + L = nreg, 0 < cs <= C), SPP (next's answer), FR (a
    read's answer). Proved: START, NEXTN (next at a batch's end: last, or
    go -> the first read with P < S), FED1 (a read with reads left: the next
    one at P3 + (j + 1) cs, no wrap, via NW), MORE/LAST/NXB (the step's Nx
    keeps the decoder's starts, for any chain result r). **Blocked on the
    stock checker**: `next` inside a batch (rest = Con) and the batch's last
    read (fed at left = 0) unfold `run(.., fuel_of(cf))`; fuel_of's
    `Nat.mul(U32.to_nat(65538), ..)` is compared one 1n+ at a time (two
    copies of the same term, 65538 deep): "machine stack overflowed". Even
    `{next(Pz{c, Con{x, t}, ..}) == SOut{more(run(Con{x, t}, c,
    fuel_of(cf)), ..)}}` fails; it checks with the lazy-delta checker (fork
    #70) or with run.bend's `fuel_of` as `Nat.add(8n,
    Nat.mul(U32.to_nat(cf_size(cf)), 65538n))` (same value; all of NEXT,
    FED0/FED2/FED were checked that way, kept out of the tree until one of
    the two is approved). Next: NEXT, FED; a Drive induction keeping
    PB + PZP/PWP; par_ends' measure (mu, then the reads left, then step 6's
    rounds).
12. **PROOF**: `par_complete` from 11 with `G.Gzip`; `par_rejects` from 11 with
    `Damaged`, by gzip-frame's argument for its reader (RI at the damage, then
    the failing step).

Steps 4, 5, 6 and 9 do not depend on 1 to 3 and can go in parallel. The large
ones are 2, 7 and 8.

**Open soundness item (member floor, xsd 5/6).** The sequential reader
rejects a back-reference into an earlier gzip member (reader.bend's
`AMem{seen}`, W.run's floor `mem_floor(from, seen)`). The parallel decoder
does not check it everywhere: both chains' `acc_rd` take an accepted
region's reader as 32 KiB along (`AMem{32768}`, so floor `pos - 32768`, no
check against the member's real start), the lanes and paired planes run
`seg_pre`/`seg` at floor 0, and `seg`'s floor goes unused on its unchecked
`D.codes` path. A stream whose member reaches back past its own start can
then decode in parallel where the sequential reader rejects it.
`par_complete` is unaffected (good streams never do this); `par_rejects`
(step 12) needs the regions' acceptance to carry the member's start, or the
lanes to check `dist + floor <= pos`, before it can be proved. The proofs
now: lanes, lseg/lstart/lchunk and the region files (.in) at floor 0;
chain-level segm/chstep/lstepn at `mem_floor(from, seen)`; lacc at
`AMem{32768}` (gmf.bend's SATM moves the member's part from floor 0).

## 6. The old design's proofs: kept or void

| file (proof/) | fate |
|---|---|
| run, pext, dist, win, subst, valid, back, lenc, lst, mem, sz, crcc | kept: the 25 spec-level laws. The new proof uses member_reset, gzip_members and crc_combine; the marker laws (11-19) stay true but are no longer used, as lanes are tied to true bytes directly |
| seg, aseg | kept (lemma A): lseg, lstart follow them; STA, `fin` used |
| aview | kept, for 5.9 |
| rest | kept; its `SEGS` has the lanes' twin; its buffer check is redone in 5.4 |
| chk | void when `bits_check` is proved (the old rd_check) |
| mstart | kept, for 5.2 |
| segm, chstep, chstep2 | kept (the chain's own steps), restated for par/chain.bend's copies |
| pair, planes, plst, sfx, pinv, pbytes, pharr, accept, accr, accw, accs | **void**: planes, and the accept step through them |
| resolve (with resolve.bend, specm.bend's `holds16`, `wok`) | void: replaced by lres RESOLVE |
| plan | partly void, see 7 |

## 7. Laws to change (for approval; nothing is changed yet)

All 38 laws are still true and still checked. When the old program goes, these
7 are about code that nothing runs. The other 6 plan laws (`plan_backoff`,
`plan_probe`, `plan_spec_find`, `plan_spec_seen`, `plan_rule3`, `plan_reset`)
stay: run.bend still takes SPEC or SEQ and the ratio from `plan`.

| law | before | after (proposed) |
|---|---|---|
| plan_budget | `16 CAP + FIXED <= BUDGET` and `CAP >= 1 MiB` | one K-region batch's lanes, tables and views are at most K * M bytes, M a constant read off CMAX, E0 and the view size |
| plan_units | a batch's regions are 1 to 16 units of 64 KiB | `cs_of(t16, bt)` is a multiple of 4096 from 64 KiB to 384 KiB, and `cs + look <= 512 KiB` (a view's array), for every plan |
| plan_tiles | batch b starts at beg and the next at its end (16 regions) | the views asked by `want` in a batch start at `p3, p3 + cs, ..` and the next batch at `p3 + K cs` |
| plan_moves | `beg < beg'` | `p3 < p3'`, while the input is not at its end (5.11) |
| plan_view | a view ends at `min(x, size)` however input arrives | a view at p has `min(cs + look, size - p)` bytes (`vw_n`), all read before it is used |
| plan_done | `plans` reaches the end with fuel `size + 1` | `dec` ends for every input (part of par_complete's proof) |
| resolve_lanes | resolve.bend's `rmap_go` puts `rmap(w, lanes)` in a byte sink | RESOLVE: `res_w` turns lanes that stand for os into an array whose bytes are os |

New laws, to be added when proved: `par_complete`, `par_rejects` (1). The
definitions `plane1`, `plane2`, `res2`, `rmap2` (specx.bend) are named by no
law and can go with the proofs that use them.

## 8. The program measured

2026-12-16, M4 (4 P + 6 E cores), silesia.tar as gzip -6, the tar tool with
xpf3's source on this decoder, medians of 9 interleaved runs (ms). Before:
the same program before the edits of 2.

| | bsdtar | t1 | t4 | t10 |
|---|---|---|---|---|
| -tzf | 188 | 299 | 129 | 104 |
| -tzf, before | | 303 | 130 | 105 |
| -xzf | 261 | 355 | 200 | 168 |
| -xzf, before (an earlier run) | 271 | 374 | 205 | 172 |

Memory: 5 MiB at one thread, about 102 MiB at 4 and 10. One thread runs
gzip-frame's reader, not this decoder.

Checked with compiled programs at 1, 4 and 10 threads:

- `-xzf` of gzip -6, gzip -1, pigz and libdeflate archives: `diff -r` finds
  no difference.
- tests/pgunzip.bend against `gzip -dc`, bytes and verdict, on 26 files: many
  members, stored, fixed and Huffman-only blocks, long runs, empty, trailing
  garbage, wrong CRC or size, a flipped byte, a truncated file. All agree but
  the truncated one: every decoder rejects it, but ours first puts out a few
  bytes decoded from the zeros past the input's end (9 at one thread, 12 in
  parallel). gzip-frame's reader does this too; it is no law's business today.
- K = 0, 1, 8, 64, 128, 200, 256, 300 on data that expands 23 times (2).

Check cost (the gate): `bun tools/rchk.ts pgzip/PROOF.bend
pgzip/PROOF-PAR.bend pgzip/PROOF-PAR2.bend pgzip/PROOF-PAR3.bend
pgzip/PROOF-BAD.bend pgzip/PROOF-PAR4.bend pgzip/PROOF-PAR5.bend
pgzip/PROOF-PAR6.bend`, stock checker, FULL=1, no TRUST; the eight roots are checked in parallel, one node each. PROOF.bend proves every law of LAWS.bend and imports the old
design's proofs and par/'s region lemmas (steps 1-9); PROOF-PAR.bend the
rounds' (step 10); PROOF-PAR2.bend the run of regions' (lft on, item 2) and
PROOF-PAR3.bend its run as data (lrg, lrun1-3);
PROOF-BAD.bend the damaged file's (lfm, lfx, lgx, lbad, lvk, lend). Split
at xpb 22, when the one root took 494 s (cluster-02): PROOF.bend 189 s, PROOF-PAR.bend 145 s,
PROOF-PAR2.bend 315 s (229 s before lok, lok2, lrs), PROOF-BAD.bend 253 s,
in parallel (xpb 22, one rchk call). PROOF-PAR3.bend (xpb 23: lrg, lrun1-3,
the run as data and its equations) was added rather than growing
PROOF-PAR2.bend; xpb 23's gate: 153 / 146 / 225 / 312 / 250 s (PROOF /
PAR / PAR2 / PAR3 / BAD). PROOF-PAR4.bend and PROOF-PAR5.bend (xpb 28, step
3: the views run.bend gives the chain) are two roots so that the one with
lvw2/lvw5 does not check lvk (SPECV, F_find.v) and lvwr's SPQ0, ~45 s each:
xpb 28's gate 153 / 144 / 311 / 233 / 254 / 302 / 360 s (PROOF / PAR /
PAR2 / PAR3 / BAD / PAR4 / PAR5).
xpb 46: PROOF-PAR5 was 398 s with no root split that helps (lvw3's closure
is all of it but lbt / lbt2 / lvw4). Its cost was three places where the
stock checker unfolds find on both sides and evaluates its table (~23 s a
side): lvw3's STE (KT(TO) given where its Equation is expected, now VWK
takes KT(TO) and rewrites by it), lvwr's SPQ0 and lvk's SPECV (now one
lemma, lvk's SPU; SPECV rewrites by it, SPQ0 is it). lvk's F_find.v
(~24 s, generated from find's text) is left. xpb 46's gate: 190 / 144 /
228 / 237 / 352 / 228 / 288 / 311 / 237 / 255 / 228 s (PROOF / PAR / PAR2
/ PAR3 / BAD / PAR4 / PAR5 / PAR6 / PAR7 / PAR8 / PAR9).
