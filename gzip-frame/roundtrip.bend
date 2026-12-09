# The gzip frame's round trip as pure functions over byte lists, for the
# laws in LAWS.bend, over gralha-deflate's byte-list round trip
# (deflate/roundtrip.bend: the batched stream, the packing as Words.read
# packs a file, the inflated array read back as a list).
import Base
import ../byte-words/words.bend as Words
import ../deflate/roundtrip.bend as R
import ./gzip.bend as Gz
import ../byte-words/lists.bend as BL

# tar -z: the gzip header, the batched stream, the trailer (CRC, size)
def gz_stream(+level: U32, +crc: U32, bs: List<&1, List<&2, U32>>, +n: U32) -> List<&2, U32>:
  BL.sinks_bytes(Con{Gz.header(Words.sink_new(), level), R.stream_parts(level, bs, [], [Gz.trailer(Words.sink_new(), crc, n)])})

def gz_list(ob: Words.Sink) -> List<&2, U32>:
  match ob:
    case Words.Sink{a, cap, pos}:
      +p = pos
      R.inf_list(Gz.decode(a, p))

def gunzip(+z: List<&2, U32>) -> List<&2, U32>:
  gz_list(BL.pack_sized(z))

# tar x -z's check as a function over byte lists: whether the decode passed
# the trailer's check (Gz.decode_verified), and its bytes when it did
def gv_list(g: Gz.Gv) -> Bool & List<&2, U32>:
  match g:
    case Gz.GzOk{a, n}:
      (True{}, R.inf_list((a, n)))
    case Gz.GzBadCrc{}:
      (False{}, [])
    case Gz.GzBadSize{}:
      (False{}, [])
    case Gz.GzBadData{}:
      (False{}, [])

def gzv_list(ob: Words.Sink) -> Bool & List<&2, U32>:
  match ob:
    case Words.Sink{a, cap, pos}:
      +p = pos
      gv_list(Gz.decode_verified(a, p))

def gunzip_verified(+z: List<&2, U32>) -> Bool & List<&2, U32>:
  gzv_list(BL.pack_sized(z))
