# gralha-deflate's laws. PROOF.bend proves each with a def of the same name;
# `bend PROOF.bend` prints ALL PROOFS CHECK once all of them hold.
import Base
import ./roundtrip.bend as R
import ../byte-words/lists.bend as BL
import ./deflate.bend as D
import ../proof-kit/array.bend as Arr
import ../proof-kit/packed.bend as Pk
import ../proof-kit/lists.bend as Lk
import ./SPEC.bend as S
import ./wdrive.bend as Wd
import ../u64/u64.bend as U64
import ./batches.bend as Bt

# Inflating what deflate wrote gives the bytes back, at every level, for
# every input of at most 16 MiB.
law roundtrip:
  for level: U32
  for xs: List<&2, U32>
  for ok: {BL.small(xs) == True{} : Bool}
  {R.inflate_bytes(R.deflate_bytes(level, xs), BL.len(xs)) == BL.bytes(xs) : List<&2, U32>}

# What tar does (gralha-gzip-frame's gzip law frames the same stream):
# any batch layout (each batch at most 60 chunks, the whole at
# most 1 GiB), each batch compressed with the bytes before it as the
# dictionary and only the last final, read back by one inflate over the
# whole stream.
law stream:
  for level: U32
  for bs: List<&1, List<&2, U32>>
  for ok: {R.batches_ok(bs) == True{} : Bool}
  for big: {BL.large(R.all_bytes(bs)) == True{} : Bool}
  {R.inflate_stream(R.stream_bytes(level, bs), BL.len(R.all_bytes(bs))) == BL.bytes(R.all_bytes(bs)) : List<&2, U32>}

# compress reads only the bytes it is given, not how deeply they are
# packed: a batch of dict + n bytes (rs: the dictionary's then the new
# ones, most recent first; dict + n <= 2^24) packed into a tree of depth d1
# or of depth d2, each with room for the bytes and 16 more (2 + d < 31),
# compresses to the same parts, at every level and final flag
law compress_depth:
  for level: U32
  for final: Bool
  for rs: List<&2, U32>
  for dict: U32
  for n: U32
  for d1: Nat
  for d2: Nat
  for hd1: {Nat.is_lt(2n+d1, 31n) == True{} : Bool}
  for hd2: {Nat.is_lt(2n+d2, 31n) == True{} : Bool}
  for hl: {Nat.add(U32.to_nat(dict), U32.to_nat(n)) == Pk.lenn(rs) : Nat}
  for hn: {Nat.is_lt(Nat.add(U32.to_nat(dict), U32.to_nat(n)), 1n+Arr.AR.P2(24n)) == True{} : Bool}
  for room1: {Nat.is_lt(Nat.add(Pk.lenn(rs), 16n), Lk.Bd(d1)) == True{} : Bool}
  for room2: {Nat.is_lt(Nat.add(Pk.lenn(rs), 16n), Lk.Bd(d2)) == True{} : Bool}
  {D.compress(Arr.AR.toArr(Pk.packr(d1, rs)), dict, n, level, final) == D.compress(Arr.AR.toArr(Pk.packr(d2, rs)), dict, n, level, final) : D.Parts}

# A batch of at most 15237120 new bytes (60 chunks of 253952), packed as in
# compress_depth, compresses to fewer than 64 parts at every level (one
# at level 0, one per chunk above)
law compress_parts:
  for level: U32
  for final: Bool
  for rs: List<&2, U32>
  for dict: U32
  for n: U32
  for d: Nat
  for hd: {Nat.is_lt(2n+d, 31n) == True{} : Bool}
  for hl: {Nat.add(U32.to_nat(dict), U32.to_nat(n)) == Pk.lenn(rs) : Nat}
  for hn: {Nat.is_lt(Nat.add(U32.to_nat(dict), U32.to_nat(n)), 1n+Arr.AR.P2(24n)) == True{} : Bool}
  for room: {Nat.is_lt(Nat.add(Pk.lenn(rs), 16n), Lk.Bd(d)) == True{} : Bool}
  for small: {U32.is_le(n, 15237120) == True{} : Bool}
  {Nat.is_lt(R.parts_count(D.parts_list(D.compress(Arr.AR.toArr(Pk.packr(d, rs)), dict, n, level, final), [])), 64n) == True{} : Bool}

# The stream's bytes, batch by batch: those of a stream of two or more
# batches (b, then c and the rest u; h: every byte before b, most recent
# first) are b's parts' bytes (b compressed with the last 32 KiB of h as
# its dictionary, not final), then the bytes of the stream from c on, with
# b's bytes pushed onto h
law stream_cons:
  for level: U32
  for b: List<&2, U32>
  for c: List<&2, U32>
  for -u: List<&1, List<&2, U32>>
  for h: List<&2, U32>
  {Lk.catb(R.stream_parts(level, Con{b, Con{c, u}}, h, []), []) == Lk.lapp(Lk.catb(D.parts_list(R.batch_parts(level, R.carry(h), b, False{}), []), []), Lk.catb(R.stream_parts(level, Con{c, u}, R.push_bytes(b, h), []), [])) : List<&2, U32>}

# The stream's size, for inputs of any size
# -----------------------------------------
# How far the encoder can expand its input: the batched stream of any
# batches that fit (batches.bend's batches_fit: each at most 60 chunks, its
# U32 count exact; any number of batches, any total size), at every level,
# each batch compressed with the bytes before it as the dictionary and only
# the last final, is at most 3/2 of the bytes and 91.5 bytes a batch more:
# 2 |stream| <= 3 |bytes| + 183 batches. (Level 0 writes stored blocks, 5
# bytes per 65535; above, a block falls back to stored when coding would
# not pay.)
law stream_size:
  for level: U32
  for bs: List<&1, List<&2, U32>>
  for fit: {Bt.batches_fit(bs) == True{} : Bool}
  {Nat.is_lt(Nat.double(Pk.lenn(R.stream_bytes(level, bs))), 1n+Nat.add(Nat.mul(3n, Pk.lenn(R.all_bytes(bs))), Nat.mul(Bt.batch_count(bs), 183n))) == True{} : Bool}

# The codec against the specification (SPEC.bend)
# -----------------------------------------------

# The encoder writes DEFLATE: at every level, for every input of at most
# 16 MiB, what deflate writes is a stream SPEC.bend accepts, decoding to the
# input, with nothing after it
law conforms:
  for level: U32
  for xs: List<&2, U32>
  for ok: {BL.small(xs) == True{} : Bool}
  S.Inflate<R.deflate_bytes(level, xs), BL.bytes(xs), []>

# ... and so does tar -z's batched stream: any batch layout (each batch at
# most 60 chunks, the whole at most 1 GiB), each batch compressed with the
# bytes before it as the dictionary and only the last final, is a stream
# SPEC.bend accepts, decoding to all the bytes, with nothing after it
law conforms_stream:
  for level: U32
  for bs: List<&1, List<&2, U32>>
  for ok: {R.batches_ok(bs) == True{} : Bool}
  for big: {BL.large(R.all_bytes(bs)) == True{} : Bool}
  S.Inflate<R.stream_bytes(level, bs), BL.bytes(R.all_bytes(bs)), []>

# ... for inputs of any size: any batches that fit (batches.bend's
# batches_fit: each at most 60 chunks, its U32 count exact), at least one
# (no batch writes no stream), any number of them and any total size, give
# a stream SPEC.bend accepts, decoding to all the bytes, with nothing after
# it. (SPEC.bend has no size bound; LAWS.bend's stream_size bounds the
# stream's length.)
law conforms_stream_u64:
  for level: U32
  for bs: List<&1, List<&2, U32>>
  for fit: {Bt.batches_fit(bs) == True{} : Bool}
  for ne: {Nat.is_lt(0n, Bt.batch_count(bs)) == True{} : Bool}
  S.Inflate<R.stream_bytes(level, bs), BL.bytes(R.all_bytes(bs)), []>

# The decoder reads DEFLATE up to 1 GiB, as tar x reads it: complete
# (below) for bytes and outputs of at most 1 GiB, with the bytes packed as
# a reader packs a file (inflate_stream: BL.pack_sized, an array sized to
# the bytes; inflate_bytes' fixed 2^25-byte array would wrap past 32 MiB)
law complete_large:
  for z: List<&2, U32>
  for out: List<&2, U32>
  for tail: List<&2, U32>
  for v: S.Inflate<z, out, tail>
  for okz: {BL.large(z) == True{} : Bool}
  for ok: {BL.large(out) == True{} : Bool}
  {R.inflate_stream(z, BL.len(out)) == out : List<&2, U32>}

# The decoder through a sliding window (window.bend), as tar x streams it:
# on bytes z that begin with any stream SPEC.bend accepts, decoding to out,
# followed by any tail (z and out of any size below 2^64: the driver keeps
# absolute offsets as U64s), the windowed inflater driven over z
# (wdrive.bend: the input whole in one array, or in windows of 2^(d + 2)
# bytes filled from z, Wd.inputs_ok; a caller that asks each time to drop
# at least 32 KiB of the output window, any such requests ss; the last
# 32 KiB are kept as the history) reads the stream to its end, stopping at
# the byte where the tail starts (|z| - |tail|), and each window it shows
# holds out's bytes from its base on, the last ending where out ends
# (Wd.ok). The fuel: at least 4 runs a byte of input and 2^20 more (P).
law window_complete:
  for z: List<&2, U32>
  for out: List<&2, U32>
  for tail: List<&2, U32>
  for v: S.Inflate<z, out, tail>
  for hz: {Nat.is_lt(Pk.lenn(z), U64.up(64n, 1n)) == True{} : Bool}
  for ho: {Nat.is_lt(Pk.lenn(out), U64.up(64n, 1n)) == True{} : Bool}
  for ss: List<&2, U32>
  for big: {Wd.all_ge(ss, 32768) == True{} : Bool}
  for d: Nat
  for cin: U32
  for inp: {Wd.inputs_ok(z, d, cin) == True{} : Bool}
  for P: Nat
  for hp: {Arr.AR.P2(20n) == P : Nat}
  for fuel: Nat
  for hf: {Nat.is_le(Nat.add(Nat.mul(4n, Pk.lenn(z)), P), fuel) == True{} : Bool}
  {Wd.ok(out, Nat.sub(Pk.lenn(z), Pk.lenn(tail)), Wd.run(fuel, z, ss, d, cin)) == True{} : Bool}

# ... and sound: what the decoder through a sliding window (window.bend, as
# tar x and gzip-frame's reader run it, with fast.bend's loop) reads to the
# end is a stream SPEC.bend accepts: for any bytes z (below 2^63), any drop
# requests, any input windows it takes (Wd.inputs_ok) and any fuel, a drive
# that says the stream ended (done) ended a stream SPEC.bend accepts,
# decoding to some out followed by some tail. window_complete then says the
# windows it showed are out's and it stopped where tail starts.
law window_sound:
  for z: List<&2, U32>
  for isb: {S.is_bytes(z) == True{} : Bool}
  for hz: {Nat.is_lt(Pk.lenn(z), U64.up(63n, 1n)) == True{} : Bool}
  for ss: List<&2, U32>
  for d: Nat
  for cin: U32
  for inp: {Wd.inputs_ok(z, d, cin) == True{} : Bool}
  for fuel: Nat
  for wins: List<&2, Wd.Wv>
  for at: U64.U64
  for hv: {Wd.run(fuel, z, ss, d, cin) == Wd.Dv{wins, True{}, at} : Wd.Dv}
  Sigma<&2, &2, List<&2, U32>, out => Sigma<&2, &2, List<&2, U32>, tail => S.Inflate<z, out, tail>>>

# The decoder reads DEFLATE: on bytes z that begin with any stream SPEC.bend
# accepts, decoding to out (at most 16 MiB), followed by any tail, inflate
# given out's length (gzip's ISIZE) gives out. (inflate has no error
# result, so its answer on bytes that are not a stream is not specified.)
law complete:
  for z: List<&2, U32>
  for out: List<&2, U32>
  for tail: List<&2, U32>
  for v: S.Inflate<z, out, tail>
  for okz: {BL.small(z) == True{} : Bool}
  for ok: {BL.small(out) == True{} : Bool}
  {R.inflate_bytes(z, BL.len(out)) == out : List<&2, U32>}

# The specification (SPEC.bend) against the RFC's own text
# --------------------------------------------------------
# SPEC.bend is what the codec is to be proved against; these laws check
# it against the examples and tables RFC 1951 itself gives.

# 3.2.2's example: code lengths (3, 3, 3, 3, 3, 2, 4, 4) for A..H give the
# codes 010, 011, 100, 101, 110, 00, 1110, 1111
law spec_rfc_example:
  {[S.codeword([3, 3, 3, 3, 3, 2, 4, 4], 0), S.codeword([3, 3, 3, 3, 3, 2, 4, 4], 1), S.codeword([3, 3, 3, 3, 3, 2, 4, 4], 2), S.codeword([3, 3, 3, 3, 3, 2, 4, 4], 3), S.codeword([3, 3, 3, 3, 3, 2, 4, 4], 4), S.codeword([3, 3, 3, 3, 3, 2, 4, 4], 5), S.codeword([3, 3, 3, 3, 3, 2, 4, 4], 6), S.codeword([3, 3, 3, 3, 3, 2, 4, 4], 7)] == [Some{[False{}, True{}, False{}]}, Some{[False{}, True{}, True{}]}, Some{[True{}, False{}, False{}]}, Some{[True{}, False{}, True{}]}, Some{[True{}, True{}, False{}]}, Some{[False{}, False{}]}, Some{[True{}, True{}, True{}, False{}]}, Some{[True{}, True{}, True{}, True{}]}] : List<&2, Maybe<&2, List<&2, Bool>>>}

# 3.2.6's table of the fixed literal/length code, at the ends of its four
# ranges: 0-143 are 00110000..10111111, 144-255 are 110010000..111111111,
# 256-279 are 0000000..0010111, 280-287 are 11000000..11000111
law spec_fixed_literals:
  {[S.codeword(S.FIXED_LL(), 0), S.codeword(S.FIXED_LL(), 143), S.codeword(S.FIXED_LL(), 144), S.codeword(S.FIXED_LL(), 255), S.codeword(S.FIXED_LL(), 256), S.codeword(S.FIXED_LL(), 279), S.codeword(S.FIXED_LL(), 280), S.codeword(S.FIXED_LL(), 287)] == [Some{[False{}, False{}, True{}, True{}, False{}, False{}, False{}, False{}]}, Some{[True{}, False{}, True{}, True{}, True{}, True{}, True{}, True{}]}, Some{[True{}, True{}, False{}, False{}, True{}, False{}, False{}, False{}, False{}]}, Some{[True{}, True{}, True{}, True{}, True{}, True{}, True{}, True{}, True{}]}, Some{[False{}, False{}, False{}, False{}, False{}, False{}, False{}]}, Some{[False{}, False{}, True{}, False{}, True{}, True{}, True{}]}, Some{[True{}, True{}, False{}, False{}, False{}, False{}, False{}, False{}]}, Some{[True{}, True{}, False{}, False{}, False{}, True{}, True{}, True{}]}] : List<&2, Maybe<&2, List<&2, Bool>>>}

# 3.2.6: the fixed distance codes 0-31 are the 5-bit numbers
law spec_fixed_distances:
  {[S.codeword(S.FIXED_DL(), 0), S.codeword(S.FIXED_DL(), 31)] == [Some{[False{}, False{}, False{}, False{}, False{}]}, Some{[True{}, True{}, True{}, True{}, True{}]}] : List<&2, Maybe<&2, List<&2, Bool>>>}

# both fixed codes are usable, and complete (Kraft sum exactly 1)
law spec_fixed_complete:
  {(S.code_ok(S.FIXED_LL()), S.code_ok(S.FIXED_DL()), S.kraft(S.FIXED_LL()), S.kraft(S.FIXED_DL())) == (True{}, True{}, 32768, 32768) : Bool & Bool & U32 & U32}

# The specification pins the output down
# ---------------------------------------
# A soundness law says some valid decoding exists; turning it into "the
# input is damaged, so the decoder fails" needs these facts about SPEC.bend
# alone (proved in proof/su1..su7).

# DEFLATE is unambiguous: a byte string begins with at most one stream
# (canonical codes with Kraft sum <= 1 are prefix codes; BFINAL, BTYPE, the
# code length count and the stored alignment leave no choice)
law spec_inflate_unique:
  for z: List<&2, U32>
  for o1: List<&2, U32>
  for t1: List<&2, U32>
  for o2: List<&2, U32>
  for t2: List<&2, U32>
  for v1: S.Inflate<z, o1, t1>
  for v2: S.Inflate<z, o2, t2>
  {(o1, t1) == (o2, t2) : List<&2, U32> & List<&2, U32>}

# ... and self-delimiting: what follows a stream is not read (list facts
# only: Inflate reads the bits of the first n bytes)
law spec_inflate_tail:
  for s: List<&2, U32>
  for t: List<&2, U32>
  for u: List<&2, U32>
  for o: List<&2, U32>
  for v: S.Inflate<List.append(&2, U32, s, t), o, t>
  S.Inflate<List.append(&2, U32, s, u), o, u>

# A stream of n bytes inflates to at most 1032 n + 258 bytes (a copy is at
# most 258 bytes for at least two code bits, a literal one byte for one, a
# stored byte one for 8)
law spec_inflate_size:
  for z: List<&2, U32>
  for out: List<&2, U32>
  for tail: List<&2, U32>
  for v: S.Inflate<z, out, tail>
  {Nat.is_le(Pk.lenn(out), Nat.add(Nat.mul(Pk.lenn(z), 1032n), 258n)) == True{} : Bool}

# What RFC 1951 leaves out has no parse: compressed data under usable codes
# (code_ok, at most 512 lengths, as every block's are) cannot go on with a
# literal/length symbol 286 or 287 (over 285) ...
law spec_codes_bad_length:
  for ll: List<&2, U32>
  for dl: List<&2, U32>
  for hk: {S.code_ok(ll) == True{} : Bool}
  for hn: {Nat.is_le(List.length(&2, U32, ll), 512n) == True{} : Bool}
  for bits: List<&2, Bool>
  for c: U32
  for b1: List<&2, Bool>
  for y: S.Sym<ll, bits, c, b1>
  for hc: {U32.is_lt(285, c) == True{} : Bool}
  for out: List<&2, U32>
  for out2: List<&2, U32>
  for rest: List<&2, Bool>
  for k: S.Codes<ll, dl, out, bits, out2, rest>
  Empty

# ... with a distance symbol 30 or 31 (over 29) after a length ...
law spec_codes_bad_distance:
  for ll: List<&2, U32>
  for dl: List<&2, U32>
  for hkl: {S.code_ok(ll) == True{} : Bool}
  for hnl: {Nat.is_le(List.length(&2, U32, ll), 512n) == True{} : Bool}
  for hkd: {S.code_ok(dl) == True{} : Bool}
  for hnd: {Nat.is_le(List.length(&2, U32, dl), 512n) == True{} : Bool}
  for bits: List<&2, Bool>
  for c: U32
  for b1: List<&2, Bool>
  for y: S.Sym<ll, bits, c, b1>
  for e: U32
  for b2: List<&2, Bool>
  for eb: S.Bits<S.len_extra(c), b1, e, b2>
  for hc: {S.len_code_ok(c, e) == True{} : Bool}
  for dc: U32
  for b3: List<&2, Bool>
  for ds: S.Sym<dl, b2, dc, b3>
  for hd: {U32.is_lt(29, dc) == True{} : Bool}
  for out: List<&2, U32>
  for out2: List<&2, U32>
  for rest: List<&2, Bool>
  for k: S.Codes<ll, dl, out, bits, out2, rest>
  Empty

# ... or with length symbol 284 and extra bits 31
law spec_codes_bad_284:
  for ll: List<&2, U32>
  for dl: List<&2, U32>
  for hk: {S.code_ok(ll) == True{} : Bool}
  for hn: {Nat.is_le(List.length(&2, U32, ll), 512n) == True{} : Bool}
  for bits: List<&2, Bool>
  for b1: List<&2, Bool>
  for y: S.Sym<ll, bits, 284, b1>
  for b2: List<&2, Bool>
  for eb: S.Bits<5n, b1, 31, b2>
  for out: List<&2, U32>
  for out2: List<&2, U32>
  for rest: List<&2, Bool>
  for k: S.Codes<ll, dl, out, bits, out2, rest>
  Empty
