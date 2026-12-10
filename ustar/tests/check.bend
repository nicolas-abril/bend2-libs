# Writes two files, archives them with create_stream, then lists the
# archive in memory (walk) and from its file (list_file). Prints the
# header's length, then each member name twice.
import Base
import ../../byte-words/words.bend as W
import ../../byte-words/io.bend as Words
import ../ustar.bend as Ustar
import ../io.bend as UstarIO
import ../../u64/u64.bend as U64

def put(+path: String, s: String) -> IO(Unit):
  do IO<Unit>:
    file : File <- Words.open_out(path)
    done : File <- Words.sink_write(path, file, W.put_str(s, W.sink_new()))
    File.close(done)

def chunk(c: Words.Chunk, +path: String, +n: U32) -> IO(Unit):
  match c:
    case Words.Chunk{file, a, got}:
      +g = got
      UstarIO.list_file(file, a, g, path, n)

def from_file(+path: String) -> IO(Unit):
  do IO<Unit>:
    n : U32 <- Words.file_size(path)
    opened : Result<&1, &1, U32 & String, File> <- File.open(path, "r")
    file : File <- Words.open_got(path, opened)
    raw : File & Result<&1, &1, U32 & String, Array<U32> & U32> <- Words.file_read_at_raw(file, 0, 512)
    c : Words.Chunk <- Words.file_read_got(path, raw)
    chunk(c, path, n)

def main() -> IO(Unit):
  do IO<Unit>:
    IO.print(Nat.show(String.length(Ustar.header("a.txt", U64.from_u32(3)))))
    Unit <- put("ustar-a.txt", "abc")
    Unit <- put("ustar-b.txt", "a longer second member\n")
    Unit <- UstarIO.create_stream(["ustar-a.txt", "ustar-b.txt"], False{}, "ustar-test.tar", True{})
    r : Array<U32> & U32 <- Words.read("ustar-test.tar")
    Unit <- UstarIO.walk(r, False{}, False{})
    from_file("ustar-test.tar")
