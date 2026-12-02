# gralha-deflate's file output: the compressed parts written in order. The
# codec (deflate.bend) does no IO, so proofs about it import no effects.
import Base
import ./deflate.bend as D
import ../byte-words/words.bend as Words
import ../byte-words/io.bend as WIO

def write_parts(parts: List<&1, Words.Sink>, +path: String, file: File) -> IO(File):
  match parts:
    case Nil{}:
      IO.pure(File, file)
    case Con{h, t}:
      do IO<File>:
        next : File <- WIO.sink_write(path, file, h)
        write_parts(t, path, next)

# the parts, in order, to file
def write(parts: D.Parts, +path: String, file: File) -> IO(File):
  write_parts(D.parts_list(parts, []), path, file)
