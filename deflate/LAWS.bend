# gralha-deflate's laws. PROOF.bend proves each with a def of the same name;
# `bend PROOF.bend` prints ALL PROOFS CHECK once all of them hold.
import Base
import ./roundtrip.bend as R
import ../ustar/tar.bend as T
import ../../bend2-tar-demo/core.bend as Tar
import ../../bend2-tar-demo/world.bend as Wo
import ../ustar/ustar.bend as Ustar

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
# tar c checks the world's names (Wo.create_ok, tar/world.bend): each name
# is safe (relative, not empty, no ".." component), at most 4096 bytes and
# named once; each file is at most 2^30 bytes; and the archive is at most
# 1 GiB. A name over 100 bytes, or one that starts with gzip's magic (which
# tar x would take for a gzip'd archive), goes in a pax 'x' header before
# its member. If the check fails, tar c dies with a message, having
# written nothing. The one remaining condition is that the world's files
# are byte strings (T.xmembers_ok: no NUL in a name, every character and
# data byte below 256). tar x checks every header's checksum and, for
# gzip'd input, the trailer's CRC32 and ISIZE; tar c's archives pass both.
#
# tar c (cf, or czf at any level and thread count) that did not die, then
# tar x (xf, xzf), gives the world back ...
law tar_real:
  for world: List<&2, Tar.Wf>
  for gz: Bool
  for level: U32
  for threads: U32
  for ok: {T.xmembers_ok(Wo.members(world)) == True{} : Bool}
  for alive: {Tar.create_died(world, Wo.names(world), gz, level, threads) == False{} : Bool}
  {Tar.run_extract(Tar.run_create(world, Wo.names(world), gz, level, threads), gz) == world : List<&2, Tar.Wf>}

# ... tar c dies exactly when the check fails ...
law tar_dies:
  for world: List<&2, Tar.Wf>
  for gz: Bool
  for level: U32
  for threads: U32
  for ok: {T.xmembers_ok(Wo.members(world)) == True{} : Bool}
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

# tar x checks what it reads. gzip'd input (z, or gzip's magic) is decoded
# whole and checked against its trailer before anything is written: if the
# decoded bytes' CRC-32 (Crc32.pure, the textbook CRC, bit by bit) is not
# the trailer's CRC32, or their count (mod 2^32) is not its ISIZE
# (Wo.gz_bad), tar x dies having written nothing ...
law tar_gz_bad:
  for bytes: List<&2, U32>
  for gz: Bool
  for bad: {Wo.gz_bad(bytes, gz) == True{} : Bool}
  {Tar.run_extract(bytes, gz) == [] : List<&2, Tar.Wf>}

# ... and a member whose header checksum fails (Ustar.header_at reads it as
# kind Ustar.bad_kind(), no type byte being that large) stops the walk at
# that member, as GNU tar does: the run, at any fuel, ends with the files
# written before it, and nothing of it or after it.
law tar_bad_header:
  for fuel: Nat
  for f: Nat
  for a: Array<U32>
  for name: String
  for size: U32
  for off: U32
  for n: U32
  for extract: Bool
  for verbose: Bool
  for files: List<&2, Tar.Wf>
  {Tar.xt_go(fuel, Tar.xt_turn(Tar.walk_next(1n+f, Ustar.Hdr{a, name, size, Ustar.bad_kind(), off, False{}}, n, extract, verbose), files)) == List.reverse(&2, Tar.Wf, files) : List<&2, Tar.Wf>}

# The command line: tar -c[z][v][0-9]f F names (z gzip, v verbose, a level
# digit, the world's names), run from boot's args, writes its archive into
# the world as the file F; tar -x[z][v]f F, run from its args on that world,
# writes the world's files back, verbose or not. F is a file of its own (not
# "-" or the standard output). The conditions are tar_real's: byte strings,
# and a tar c that did not die (it dies exactly when the check fails).
law tar_cli:
  for z: Bool
  for cv: Bool
  for k: Nat
  for xv: Bool
  for world: List<&2, Tar.Wf>
  for threads: U32
  for f: String
  for ok: {T.xmembers_ok(Wo.members(world)) == True{} : Bool}
  for dash: {String.eq(f, "-") == False{} : Bool}
  for out: {String.eq(f, "/dev/stdout") == False{} : Bool}
  for alive: {Tar.cli_create_died(world, Wo.c_args(z, cv, k, f, Wo.names(world)), threads) == False{} : Bool}
  {Tar.cli_extract(Tar.cli_create(world, Wo.c_args(z, cv, k, f, Wo.names(world)), threads), Wo.x_args(z, xv, f)) == world : List<&2, Tar.Wf>}
