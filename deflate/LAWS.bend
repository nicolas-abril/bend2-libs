# gralha-deflate's laws. PROOF.bend proves each with a def of the same name;
# `bend PROOF.bend` prints ALL PROOFS CHECK once all of them hold.
import Base
import ./roundtrip.bend as R
import ./tar.bend as T
import ../tar/core.bend as Tar
import ../tar/world.bend as Wo

# Inflating what deflate wrote gives the bytes back, at every level, for
# every input of at most 16 MiB.
law roundtrip:
  for level: U32
  for xs: List<&2, U32>
  for ok: {R.small(xs) == True{} : Bool}
  {R.inflate_bytes(R.deflate_bytes(level, xs), R.len(xs)) == R.bytes(xs) : List<&2, U32>}

# What tar does: any batch layout (each batch at most 60 chunks, the whole at
# most 1 GiB), each batch compressed with the bytes before it as the
# dictionary and only the last final, read back by one inflate over the
# whole stream.
law stream:
  for level: U32
  for bs: List<&1, List<&2, U32>>
  for ok: {R.batches_ok(bs) == True{} : Bool}
  for big: {R.large(R.all_bytes(bs)) == True{} : Bool}
  {R.inflate_stream(R.stream_bytes(level, bs), R.len(R.all_bytes(bs))) == R.bytes(R.all_bytes(bs)) : List<&2, U32>}

# tar -z / tar x: the same stream in its gzip frame (the CRC is not read
# back, so any value), read back by gzip-frame's decode
law gzip:
  for level: U32
  for crc: U32
  for bs: List<&1, List<&2, U32>>
  for ok: {R.batches_ok(bs) == True{} : Bool}
  for big: {R.large(R.all_bytes(bs)) == True{} : Bool}
  {R.gunzip(R.gz_stream(level, crc, bs, R.len(R.all_bytes(bs)))) == R.bytes(R.all_bytes(bs)) : List<&2, U32>}

# tar c / tar x, the real tool (tar/core.bend). Before writing anything,
# tar c checks the world's names (Wo.create_ok, tar/world.bend): the first
# name does not start with gzip's magic (tar x reads such an archive as
# gzip'd, as bsdtar does); each name is safe (relative, not empty, no ".."
# component), at most 100 bytes and named once; each file is at most 2^30
# bytes; and the archive is at most 1 GiB. If the check fails, tar c dies
# with a message. The world's files are byte strings (T.members_ok: no NUL
# in a name, every character and data byte below 256), and big says the
# archive fits 1 GiB, which create_ok checks but the proof still assumes.
#
# tar c (cf, or czf at any level and thread count) that did not die, then
# tar x (xf, xzf), gives the world back ...
law tar_real:
  for world: List<&2, Tar.Wf>
  for gz: Bool
  for level: U32
  for threads: U32
  for ok: {T.members_ok(Wo.members(world)) == True{} : Bool}
  for big: {R.large(T.archive(Wo.members(world))) == True{} : Bool}
  for alive: {Tar.create_died(world, Wo.names(world), gz, level, threads) == False{} : Bool}
  {Tar.run_extract(Tar.run_create(world, Wo.names(world), gz, level, threads), gz) == world : List<&2, Tar.Wf>}

# ... tar c dies exactly when the check fails ...
law tar_dies:
  for world: List<&2, Tar.Wf>
  for gz: Bool
  for level: U32
  for threads: U32
  for ok: {T.members_ok(Wo.members(world)) == True{} : Bool}
  for big: {R.large(T.archive(Wo.members(world))) == True{} : Bool}
  {Tar.create_died(world, Wo.names(world), gz, level, threads) == Bool.not(Wo.create_ok(world)) : Bool}

# ... and when it fails, for any world, with no other condition ...
law tar_check:
  for world: List<&2, Tar.Wf>
  for gz: Bool
  for level: U32
  for threads: U32
  for bad: {Wo.create_ok(world) == False{} : Bool}
  {Tar.create_died(world, Wo.names(world), gz, level, threads) == True{} : Bool}

# ... and a tar c that died wrote nothing, for any world and names.
law tar_dead_empty:
  for world: List<&2, Tar.Wf>
  for names: List<&2, String>
  for gz: Bool
  for level: U32
  for threads: U32
  for dead: {Tar.create_died(world, names, gz, level, threads) == True{} : Bool}
  {Tar.run_create(world, names, gz, level, threads) == [] : List<&2, U32>}

# tar x of any bytes, plain or gzip'd (gz; gzip'd input is detected by its
# magic either way), stops within its 2^32 requests (the walk's fuel is the
# archive's block count) ...
law tar_total:
  for bytes: List<&2, U32>
  for gz: Bool
  {Tar.extract_done(bytes, gz) == True{} : Bool}

# ... and every file it writes has a safe relative name (Tar.name_ok: no
# leading '/', not empty, no ".." component). tar x drops leading '/'s,
# skips (with a message) names that are then empty or have a ".."
# component, and skips every entry that is not a regular file.
law tar_safe:
  for bytes: List<&2, U32>
  for gz: Bool
  {Wo.safe_all(Tar.run_extract(bytes, gz)) == True{} : Bool}
