# gralha-gzip-frame's file output: a whole buffer as one gzip member. The
# container itself (header, trailer, decode) is pure, in gzip.bend.
import Base
import ../byte-words/words.bend as Words
import ../byte-words/io.bend as WIO
import ../crc32/crc32.bend as Crc32
import ../deflate/deflate.bend as Deflate
import ../deflate/io.bend as DIO
import ./gzip.bend as G

def write_crc(r: Array<U32> & U32, +path: String, file: File, +n: U32, +level: U32) -> IO(File):
  (a, crc) = r
  +c = crc
  do IO<File>:
    head : File <- WIO.sink_write(path, file, G.header(Words.sink_new(), level))
    body : File <- DIO.write(Deflate.compress(a, 0, n, level, True{}), path, head)
    WIO.sink_write(path, body, G.trailer(Words.sink_new(), c, n))

# the n bytes of a, compressed at level (0-9) as one gzip member, written
# to file; a holds three spare zero words past n, as Words.read leaves it
def write(+path: String, file: File, a: Array<U32>, +n: U32, +level: U32) -> IO(File):
  do IO<File>:
    r : Array<U32> & U32 <- Crc32.update(path, a, 0, n, 0)
    write_crc(r, path, file, n, level)
