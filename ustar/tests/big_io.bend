# The first 4096 bytes of the archive io.bend's batch source makes of
# the file named "big" (sizes from the file system: file_size64), written
# to big.head, to compare with bsdtar's (tests/big_io.sh).
import Base
import ../ustar.bend as Ustar
import ../io.bend as UIO
import ../../byte-words/words.bend as W
import ../../byte-words/io.bend as WIO

def save(bt: Ustar.Bt) -> IO(Unit):
  match bt:
    case Ustar.Bt{src, ob, done}:
      do IO<Unit>:
        file : File <- WIO.open_out("big.head")
        done2 : File <- WIO.sink_write("big.head", file, ob)
        File.close(done2)

def main() -> IO(Unit):
  do IO<Unit>:
    ms : List<&1, Ustar.Tm> <- UIO.manifest(["big"], False{})
    bt : Ustar.Bt <- UIO.fill(8n, True{}, Ustar.GFiles{ms}, W.sink_new(), 4096)
    save(bt)
