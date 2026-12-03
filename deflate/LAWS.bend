# gralha-deflate's laws. PROOF.bend proves each with a def of the same name;
# `bend PROOF.bend` prints ALL PROOFS CHECK once all of them hold.
import Base
import ./roundtrip.bend as R
import ./tar.bend as T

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

# tar c / tar x: unpacking the archive tar writes gives back every member,
# name and bytes, in order, for names of at most 100 bytes with no NUL and
# archives of at most 1 GiB
law tar:
  for ms: List<&1, T.Member>
  for ok: {T.members_ok(ms) == True{} : Bool}
  for big: {R.large(T.archive(ms)) == True{} : Bool}
  {T.unarchive(T.archive(ms)) == ms : List<&1, T.Member>}

# tar czf / tar xzf: the archive, compressed in any batch layout and framed
# as gzip, decoded and unpacked gives back every member
law tgz:
  for level: U32
  for crc: U32
  for ms: List<&1, T.Member>
  for bs: List<&1, List<&2, U32>>
  for same: {R.all_bytes(bs) == T.archive(ms) : List<&2, U32>}
  for ok: {R.batches_ok(bs) == True{} : Bool}
  for mok: {T.members_ok(ms) == True{} : Bool}
  for big: {R.large(T.archive(ms)) == True{} : Bool}
  {T.unarchive(R.gunzip(R.gz_stream(level, crc, bs, R.len(T.archive(ms))))) == ms : List<&1, T.Member>}
