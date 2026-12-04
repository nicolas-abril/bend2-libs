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

# tar c / tar x, the real tool (tar/core.bend): tar cf (or czf, at any
# level and thread count) of a world's files, then tar xf (xzf), gives the
# world back. world_ok (tar/world.bend): the names are distinct, each at most
# 100 bytes with no NUL; every character and data byte is below 256; the
# first name does not start with gzip's magic (tar x reads such an archive
# as gzip'd, as bsdtar does); and the archive is at most 1 GiB.
law tar_real:
  for world: List<&2, Tar.Wf>
  for gz: Bool
  for level: U32
  for threads: U32
  for ok: {Wo.world_ok(world) == True{} : Bool}
  {Tar.run_extract(Tar.run_create(world, Wo.names(world), gz, level, threads), gz) == world : List<&2, Tar.Wf>}
