# Spec-level laws for parallel gzip decoding (PAR-PLAN.md). PROOF.bend
# proves each with a def of the same name. They hold of SPEC.bend's
# relational DEFLATE and gzip specs alone, for every decoder; the
# implementation's laws (par_inflate == seq_inflate) build on them.
import Base
import ../deflate/SPEC.bend as S
import ../gzip-frame/SPEC.bend as G
import ../crc32/crc32.bend as Crc32
import ./specx.bend as X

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
