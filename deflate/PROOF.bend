# Proofs of LAWS.bend. The plan, the layers and what each has proven so far
# are in PROOF-PLAN.md.
import Base
import ./LAWS.bend as Laws
import ./roundtrip.bend as R
import ./proof/rtw.bend as Rw
import ./proof/stl6.bend as S6
import ./proof/bln3.bend as Bl3
import ../byte-words/lists.bend as BL
import ./proof/cdi3.bend as I3
import ./proof/cdi4.bend as I4
import ./proof/stl1.bend as F1
import ./deflate.bend as D
import ../proof-kit/array.bend as Arr
import ../proof-kit/packed.bend as Pk
import ../proof-kit/lists.bend as Lk
import ./proof/cs13.bend as C13
import ./proof/cr8.bend as Cr8
import ./proof/cr9.bend as Cr9
import ./proof/cs14.bend as C14
import ./proof/wtop3.bend as Wt3
import ./proof/spec.bend as Sm
import ./SPEC.bend as S
import ./proof/ssz.bend as Sz
import ./proof/cfu.bend as Cu
import ./proof/su5.bend as Su5
import ./proof/su6.bend as Su6
import ./proof/su7.bend as Su7
import ./proof/sv1.bend as Sv1
import ./proof/sv2.bend as Sv2
import ./proof/sv3.bend as Sv3
import ./proof/sv4.bend as Sv4
import ./proof/sv5.bend as Sv5
import ./proof/sv6.bend as Sv6
import ./proof/sf1.bend as Sf1
import ./proof/sf2.bend as Sf2
import ./proof/sh1.bend as Sh1
import ./proof/sh2.bend as Sh2
import ./proof/sf3.bend as Sf3
import ./proof/sf4.bend as Sf4
import ./proof/sf5.bend as Sf5
import ./proof/sh3.bend as Sh3
import ./proof/sh4.bend as Sh4
import ./proof/sw1.bend as Sw1
import ./proof/fviewc.bend as Fvc
import ./proof/fnear.bend as Fnr
import ./proof/floopc.bend as Flc
import ./proof/sf3c.bend as Sf3c
import ./proof/fnear2.bend as Fnr2
import ./proof/sf4c.bend as Sf4c
import ./proof/sf5c.bend as Sf5c
import ./proof/ffs.bend as Ffs
import ./proof/ffz.bend as Ffz
import ./proof/ffl.bend as Ffl
import ./proof/ffw.bend as Ffw
import ./proof/wfar.bend as Wfar
import ./proof/ffr.bend as Ffr
import ./proof/fhd.bend as Fhd
import ./proof/fwalk.bend as Fwk
import ./proof/fsize.bend as Fsz
import ./proof/fcall.bend as Fcl
import ./proof/s5h.bend as S5h
import ./proof/s5end.bend as S5e
import ./proof/s5fin.bend as S5f
import ./proof/s5rest.bend as S5r
import ./proof/s5bk.bend as S5bk
import ./proof/s5tr.bend as S5tr
import ./proof/s5j.bend as S5j
import ./proof/s5sh.bend as S5sh
import ./proof/s5hd.bend as S5hd
import ./proof/s5sd.bend as S5sd
import ./proof/s5hu.bend as S5hu
import ./proof/s5dr.bend as S5dr
import ./proof/s5top.bend as S5top
import ./proof/s5rm.bend as S5rm
import ./proof/s5bkm.bend as S5bkm
import ./proof/s5mst.bend as S5mst
import ./proof/s5jm.bend as S5jm
import ./proof/s5shm.bend as S5shm
import ./proof/s5hdm.bend as S5hdm
import ./proof/s5sdm.bend as S5sdm
import ./proof/s5hum.bend as S5hum
import ./proof/s5drm.bend as S5drm
import ./proof/s5mtop.bend as S5mtop

# The law: rtw's RTP is RT.lv, which splits on c = U32.is_eq(level, 0) (level 0: top0's
# L0LAW.l; level != 0: entile11's LAW.gt0 with dfw4's PCKXQ and hb6's
# HB.gt0Y), from the chunks' room budgets at writer depth 18, which HR
# proves for every small input (room18's HRXQ).
def Laws.roundtrip(level, xs, ok):
  Rw.RTP(level, xs, ok)

# The stream law: proof/stl6's STREAM.c (the law for bs from the law for a
# Data copy c, up(c) == bs) given the per-batch list for c, bln3's BLc (each
# batch's stream facts, bhbrb's BRH, and its output bound, stl1's BLEN, at
# Q = 2^15, Cb = Bd(13)). bs is a List<&1, ..>, used once: Lk.DUP makes
# the copy (proof-kit lists.bend). gralha-gzip-frame proves its gzip law the same way.
def LS(+level: U32, -bs: List<&1, List<&2, U32>>, r: Sigma<&2, &2, List<&2, List<&2, U32>>, c => {Lk.up(c) == bs : List<&1, List<&2, U32>>}>, +ok: {R.batches_ok(bs) == True{} : Bool}, +big: {BL.large(R.all_bytes(bs)) == True{} : Bool}) -> {R.inflate_stream(R.stream_bytes(level, bs), BL.len(R.all_bytes(bs))) == BL.bytes(R.all_bytes(bs)) : List<&2, U32>}:
  match r:
    case (+c, +ec):
      S6.STREAM.c(level, bs, c, ec, ok, big, Bl3.BLc(level, c, S6.OKc(bs, c, ec, ok), S6.BIGc(bs, c, ec, big)))

def Laws.stream(level, bs, ok, big):
  LS(level, bs, Lk.DUP(bs), ok, big)

# compress_depth: cdi3's DBG (the batch at any two depths, level 0's stored
# writer or the chunks' records, cdi1's blD.eq) at compress's choice
# U32.is_eq(level, 0)
def CD(+level: U32, +final: Bool, +rs: List<&2, U32>, +dict: U32, +n: U32, +d1: Nat, +d2: Nat, +hd1: {Nat.is_lt(2n+d1, 31n) == True{} : Bool}, +hd2: {Nat.is_lt(2n+d2, 31n) == True{} : Bool}, +hl: {Nat.add(U32.to_nat(dict), U32.to_nat(n)) == Pk.lenn(rs) : Nat}, +hn: {Nat.is_lt(Nat.add(U32.to_nat(dict), U32.to_nat(n)), 1n+Arr.AR.P2(24n)) == True{} : Bool}, +room1: {Nat.is_lt(Nat.add(Pk.lenn(rs), 16n), Lk.Bd(d1)) == True{} : Bool}, +room2: {Nat.is_lt(Nat.add(Pk.lenn(rs), 16n), Lk.Bd(d2)) == True{} : Bool}) -> {D.compress(Arr.AR.toArr(Pk.packr(d1, rs)), dict, n, level, final) == D.compress(Arr.AR.toArr(Pk.packr(d2, rs)), dict, n, level, final) : D.Parts}:
  I3.DBG(U32.is_eq(level, 0), rs, dict, n, level, final, d1, d2, hd1, hd2, hl, hn, room1, room2, Arr.AR.P2(17n), {==})

def Laws.compress_depth(level, final, rs, dict, n, d1, d2, hd1, hd2, hl, hn, room1, room2):
  CD(level, final, rs, dict, n, d1, d2, hd1, hd2, hl, hn, room1, room2)

# compress_parts: cdi4's E2 (one part at level 0; above, one per chunk,
# at most 60 for n <= 60 * 253952)
def Laws.compress_parts(level, final, rs, dict, n, d, hd, hl, hn, room, small):
  I4.E2(rs, dict, n, level, final, d, hd, hl, hn, room, small)

# stream_cons: stl1's EZ, with its bytes of b's parts (PC) as catb of
# their list (PA)
def SC(+level: U32, +b: List<&2, U32>, +c: List<&2, U32>, -u: List<&1, List<&2, U32>>, +h: List<&2, U32>) -> {Lk.catb(R.stream_parts(level, Con{b, Con{c, u}}, h, []), []) == Lk.lapp(Lk.catb(D.parts_list(R.batch_parts(level, R.carry(h), b, False{}), []), []), Lk.catb(R.stream_parts(level, Con{c, u}, R.push_bytes(b, h), []), [])) : List<&2, U32>}:
  Equal.trans(List<&2, U32>, Lk.catb(R.stream_parts(level, Con{b, Con{c, u}}, h, []), []), Lk.lapp(F1.PC(R.batch_parts(level, R.carry(h), b, False{}), []), Lk.catb(R.stream_parts(level, Con{c, u}, R.push_bytes(b, h), []), [])), Lk.lapp(Lk.catb(D.parts_list(R.batch_parts(level, R.carry(h), b, False{}), []), []), Lk.catb(R.stream_parts(level, Con{c, u}, R.push_bytes(b, h), []), [])),
    F1.EZ(level, b, c, u, h),
    Equal.cong(List<&2, U32>, List<&2, U32>, z => Lk.lapp(z, Lk.catb(R.stream_parts(level, Con{c, u}, R.push_bytes(b, h), []), [])), F1.PC(R.batch_parts(level, R.carry(h), b, False{}), []), Lk.catb(D.parts_list(R.batch_parts(level, R.carry(h), b, False{}), []), []), Equal.sym(List<&2, U32>, Lk.catb(D.parts_list(R.batch_parts(level, R.carry(h), b, False{}), []), []), F1.PC(R.batch_parts(level, R.carry(h), b, False{}), []), F1.PA(R.batch_parts(level, R.carry(h), b, False{}), [], []))))

def Laws.stream_cons(level, b, c, u, h):
  SC(level, b, c, u, h)

# stream_size: ssz's SS (per batch bln3's BLEN.all at Cb = 183, room from
# batches_fit; stl1's EZ splits the stream at each batch; the bounds sum to
# 3 bytes and 183 a batch), through a Data copy of the batches
def Laws.stream_size(level, bs, fit):
  Sz.SS(level, bs, Lk.DUP(bs), fit)

# conforms: cr8's CF. The encoder's stream as the roundtrip has it (top0's
# blocks at level 0, the chunks' RTH at level != 0, now with the last pad
# under a byte) read as SPEC.bend's derivation by cr7's infl (blocks, cr7;
# dynamic, cr6; stored and fixed, cr5; code-length fields, cr4; codes,
# lengths and codewords, cr1-cr3); the output is bytes, as every byte is
# read back from a Sink masked to 8 bits.
def Laws.conforms(level, xs, ok):
  Cr8.CF(level, xs, ok)

# conforms_stream: cr9's CS.c (stl1's SFOLD joins the batches' streams,
# each over the bytes before it, into one model stream with the last
# batch's pad under a byte; cr7's infl reads it as SPEC.bend's derivation;
# the bytes are bytes, read back from Sinks), given bln3's per-batch list
# for a Data copy c of bs, as in the stream law
def LCS(+level: U32, -bs: List<&1, List<&2, U32>>, r: Sigma<&2, &2, List<&2, List<&2, U32>>, c => {Lk.up(c) == bs : List<&1, List<&2, U32>>}>, +ok: {R.batches_ok(bs) == True{} : Bool}, +big: {BL.large(R.all_bytes(bs)) == True{} : Bool}) -> S.Inflate<R.stream_bytes(level, bs), BL.bytes(R.all_bytes(bs)), []>:
  match r:
    case (+c, +ec):
      Cr9.CS.c(level, bs, c, ec, ok, Sm.p2(15n), {==}, Lk.Bd(13n), Bl3.BLc(level, c, S6.OKc(bs, c, ec, ok), S6.BIGc(bs, c, ec, big)))

def Laws.conforms_stream(level, bs, ok, big):
  LCS(level, bs, Lk.DUP(bs), ok, big)

# conforms_stream_u64: cfu's CSU. As conforms_stream, with the per-batch
# list built from batches_fit (each batch's exact count and batch_ok give
# its 2^24 room with the dictionary: ssz's HBF) instead of bln3's BLc, so
# no batch count or total bound; at least one batch for cr9's CS.go
def Laws.conforms_stream_u64(level, bs, fit, ne):
  Cu.CSU(level, bs, Lk.DUP(bs), fit, ne)

# complete: cs13's complete. An Inflate derivation's blocks are a model
# stream with its stored paddings (cs11, from cs6-cs10's bridges per
# structure), the derivation's output is bytes (cs12), and the decoder
# reads any such stream (cs13's DTp, top.bend's DT with any padding).
def Laws.complete(z, out, tail, v, okz, ok):
  C13.complete(z, out, tail, v, okz, ok)

# complete_large: cs14's complete_large. As complete, over inflate_stream
# (pack_sized): dts's decoder from any start byte at any depth, now with any
# stored padding (cs14's DTSp, decp's DECp.p), at pack_sized's depth
# (ISTp), with the 1 GiB bounds of the stream law (d = 29).
def Laws.complete_large(z, out, tail, v, okz, ok):
  C14.complete_large(z, out, tail, v, okz, ok)

# window_complete: wtop3's WC. The drive's invariant (wdv's DI: a live
# snapshot of the model on z's window, the windows shown so far out's
# bytes, the fuel measure falling) holds at run's first state (wtop2's
# CORE: inputs_ok's two modes, wtop.bend) and each run keeps it (wdv's
# DSTEP), so the drive ends ok (DRV). Offsets in z and out are U64s (wu64);
# the fuel bounds out by z (wratio: at most 2064 bytes per input byte).
def Laws.window_complete(z, out, tail, v, hz, ho, ss, big, d, cin, inp, P, hp, fuel, hf):
  Wt3.WC(z, out, tail, v, hz, ho, ss, big, d, cin, inp, P, hp, fuel, hf)

# window_sound: s5top's window_sound.sz1. The drive's first state is
# completeness's snapshot with the input modes' facts (SOUND.m); each slice
# of a run that ends done steps back to the model (s5dr's DRV), so the run
# read a stream (s5rest's START). |z| < 2^63 and d < 29 give the far walk's
# size fact |z| + 2^17 < 2^64 (fsize's SZ1).
def Laws.window_sound(z, isb, hz, ss, d, cin, inp, fuel, wins, at, hv):
  S5top.window_sound.sz1(z, isb, hz, ss, d, cin, inp, fuel, wins, at, hv)

# The specification's checks against the RFC: each is a computation
def Laws.spec_rfc_example():
  {==}

def Laws.spec_fixed_literals():
  {==}

def Laws.spec_fixed_distances():
  {==}

def Laws.spec_fixed_complete():
  {==}

# The specification pins the output down (proof/su1..su7): two parses of
# one byte string read the same codewords (canonical codes are prefix
# codes), fields, block types, stored paddings and block runs, so write the
# same output and stop at the same byte
def Laws.spec_inflate_unique(z, o1, t1, o2, t2, v1, v2):
  Su5.inflate.u(Sm.p2(15n), {==}, z, o1, t1, o2, t2, v1, v2)

def Laws.spec_inflate_tail(s, t, u, o, v):
  Su5.inflate.tail(s, t, u, o, v)

def Laws.spec_inflate_size(z, out, tail, v):
  Su6.inflate.size(z, out, tail, v)

def Laws.spec_codes_bad_length(ll, dl, hk, hn, bits, c, b1, y, hc, out, out2, rest, k):
  Su7.law.len(ll, dl, hk, hn, bits, c, b1, y, hc, out, out2, rest, k)

def Laws.spec_codes_bad_distance(ll, dl, hkl, hnl, hkd, hnd, bits, c, b1, y, e, b2, eb, hc, dc, b3, ds, hd, out, out2, rest, k):
  Su7.law.dist(ll, dl, hkl, hnl, hkd, hnd, bits, c, b1, y, e, b2, eb, hc, dc, b3, ds, hd, out, out2, rest, k)

def Laws.spec_codes_bad_284(ll, dl, hk, hn, bits, b1, y, b2, eb, out, out2, rest, k):
  Su7.law.long(ll, dl, hk, hn, bits, b1, y, b2, eb, out, out2, rest, k)
