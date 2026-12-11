# gralha-byte-words' file effects: packed words to and from files. The
# pure layer (Sink, byte_at, le32_at, put_byte, ...) is words.bend; this
# file adds only what does IO, so that code which never touches a file
# (and the proofs about it) imports no foreign effects.
import Base
import ./words.bend as W

# Files
# -----
# a file's bytes come and go as words: four bytes to a word,
# little-endian, zero padded past the end with three spare words, so
# the codec's windows never fall off. The effects are foreign C and JS
# under effs/. A `_raw` effect answers its Result; its plain twin exits
# the program with the error instead.

def read_raw(path: String) -> IO(Result<&1, &1, U32 & String, Array<U32> & U32>):
  import "./effs/words_read.c"
  import "./effs/words_read.js"

def write_raw(path: String, a: Array<U32>, +start: U32, +n: U32) -> IO(Array<U32> & Result<&1, &1, U32 & String, Unit>):
  import "./effs/words_write.c"
  import "./effs/words_write.js"

def fill_at_raw(path: String, +file_off: U32, a: Array<U32>, +start: U32, +n: U32) -> IO(Array<U32> & Result<&1, &1, U32 & String, Unit>):
  import "./effs/words_fill_at.c"
  import "./effs/words_fill_at.js"

# fill_at_raw at the 64-bit offset off_hi * 2^32 + off_lo
def fill_at64_raw(path: String, +off_hi: U32, +off_lo: U32, a: Array<U32>, +start: U32, +n: U32) -> IO(Array<U32> & Result<&1, &1, U32 & String, Unit>):
  import "./effs/words_fill_at64.c"
  import "./effs/words_fill_at64.js"

# up to n bytes of the standard input, in order, into a from byte start:
# the count read (below n only at the input's end)
def fill_in_raw(a: Array<U32>, +start: U32, +n: U32) -> IO(Array<U32> & Result<&1, &1, U32 & String, U32>):
  import "./effs/words_fill_in.c"
  import "./effs/words_fill_in.js"

# a file's byte count as (hi, lo), worth hi * 2^32 + lo (fstat)
def size64_raw(path: String) -> IO(Result<&1, &1, U32 & String, U32 & U32>):
  import "./effs/words_size64.c"
  import "./effs/words_size64.js"

def append_raw(path: String, a: Array<U32>, +header_n: U32, input: String, +pad_n: U32, +first: U32) -> IO(Array<U32> & Result<&1, &1, U32 & String, Unit>):
  import "./effs/stream_append.c"
  import "./effs/stream_append.js"

def append_at_raw(path: String, a: Array<U32>, +start: U32, +n: U32) -> IO(Array<U32> & Result<&1, &1, U32 & String, Unit>):
  import "./effs/words_append.c"
  import "./effs/words_append.js"

def copy_range(src: Array<U32>, +src_at: U32, dst: Array<U32>, +dst_at: U32, +n: U32) -> IO(Array<U32> & Array<U32>):
  import "./effs/words_copy_range.c"
  import "./effs/words_copy_range.js"

def file_write_raw(file: File, a: Array<U32>, +start: U32, +n: U32) -> IO(File & Array<U32> & Result<&1, &1, U32 & String, Unit>):
  import "./effs/file_words_write.c"
  import "./effs/file_words_write.js"

def file_read_at_raw(file: File, +offset: U32, +max: U32) -> IO(File & Result<&1, &1, U32 & String, Array<U32> & U32>):
  import "./effs/file_words_read_at.c"
  import "./effs/file_words_read_at.js"

def open_out_raw(path: String) -> IO(Result<&1, &1, U32 & String, File>):
  import "./effs/output_open.c"
  import "./effs/output_open.js"

def fail(what: String, e: U32 & String) -> IO(Unit):
  (code, msg) = e
  IO.die(Unit, 1, what ++ ": " ++ msg)

def read_got(what: String, r: Result<&1, &1, U32 & String, Array<U32> & U32>) -> IO(Array<U32> & U32):
  match r:
    case Done{v}:
      IO.pure(Array<U32> & U32, v)
    case Fail{e}:
      do IO<Array<U32> & U32>:
        Unit <- fail(what, e)
        IO.die(Array<U32> & U32, 1, "unreachable")

def read(+path: String) -> IO(Array<U32> & U32):
  do IO<Array<U32> & U32>:
    r : Result<&1, &1, U32 & String, Array<U32> & U32> <- read_raw(path)
    read_got(path, r)

def size_got(what: String, r: Result<&1, &1, U32 & String, U32>) -> IO(U32):
  match r:
    case Done{n}:
      IO.pure(U32, n)
    case Fail{e}:
      do IO<U32>:
        Unit <- fail(what, e)
        IO.die(U32, 1, "unreachable")

def wr_done(what: String, r: Array<U32> & Result<&1, &1, U32 & String, Unit>) -> IO(Array<U32>):
  (a, w) = r
  match w:
    case Done{u}:
      IO.pure(Array<U32>, a)
    case Fail{e}:
      do IO<Array<U32>>:
        Unit <- fail(what, e)
        return a

# n bytes of a from byte start; the words come back
def write(+path: String, a: Array<U32>, +start: U32, +n: U32) -> IO(Array<U32>):
  do IO<Array<U32>>:
    r : Array<U32> & Result<&1, &1, U32 & String, Unit> <- write_raw(path, a, start, n)
    wr_done(path, r)

def fill_at(+path: String, +file_off: U32, a: Array<U32>, +start: U32, +n: U32) -> IO(Array<U32>):
  do IO<Array<U32>>:
    r : Array<U32> & Result<&1, &1, U32 & String, Unit> <- fill_at_raw(path, file_off, a, start, n)
    wr_done(path, r)

# fill_at at the 64-bit offset off_hi * 2^32 + off_lo (files past 4 GiB)
def fill_at64(+path: String, +off_hi: U32, +off_lo: U32, a: Array<U32>, +start: U32, +n: U32) -> IO(Array<U32>):
  do IO<Array<U32>>:
    r : Array<U32> & Result<&1, &1, U32 & String, Unit> <- fill_at64_raw(path, off_hi, off_lo, a, start, n)
    wr_done(path, r)

def in_got(r: Array<U32> & Result<&1, &1, U32 & String, U32>) -> IO(Array<U32> & U32):
  (a, w) = r
  match w:
    case Done{n}:
      IO.pure(Array<U32> & U32, (a, n))
    case Fail{e}:
      do IO<Array<U32> & U32>:
        Unit <- fail("/dev/stdin", e)
        return (a, 0)

# up to n bytes of the standard input, in order (each call goes on where
# the last stopped), into a from byte start; the words come back with the
# count read, below n only at the input's end (a pipe is read until n
# bytes come or it ends)
def fill_in(a: Array<U32>, +start: U32, +n: U32) -> IO(Array<U32> & U32):
  do IO<Array<U32> & U32>:
    r : Array<U32> & Result<&1, &1, U32 & String, U32> <- fill_in_raw(a, start, n)
    in_got(r)

def size64_got(what: String, r: Result<&1, &1, U32 & String, U32 & U32>) -> IO(U32 & U32):
  match r:
    case Done{v}:
      IO.pure(U32 & U32, v)
    case Fail{e}:
      do IO<U32 & U32>:
        Unit <- fail(what, e)
        IO.die(U32 & U32, 1, "unreachable")

# a file's byte count as (hi, lo), worth hi * 2^32 + lo: any size (fstat);
# file_size answers a U32 and fails past 4 GiB
def file_size64(+path: String) -> IO(U32 & U32):
  do IO<U32 & U32>:
    r : Result<&1, &1, U32 & String, U32 & U32> <- size64_raw(path)
    size64_got(path, r)

# n bytes of a from byte start, appended to path ("/dev/stdout": the
# standard output); the words come back
def append_at(+path: String, a: Array<U32>, +start: U32, +n: U32) -> IO(Array<U32>):
  do IO<Array<U32>>:
    r : Array<U32> & Result<&1, &1, U32 & String, Unit> <- append_at_raw(path, a, start, n)
    wr_done(path, r)

def drop(a: Array<U32>) -> IO(Unit):
  IO.pure(Unit, Unit{})

def open_got(what: String, r: Result<&1, &1, U32 & String, File>) -> IO(File):
  match r:
    case Done{file}:
      IO.pure(File, file)
    case Fail{e}:
      do IO<File>:
        Unit <- fail(what, e)
        IO.die(File, 1, "unreachable")

def open_out(+path: String) -> IO(File):
  do IO<File>:
    r : Result<&1, &1, U32 & String, File> <- open_out_raw(path)
    open_got(path, r)

def size_close(what: String, r: File & Result<&1, &1, U32 & String, U32>) -> IO(U32):
  (file, v) = r
  do IO<U32>:
    Unit <- File.close(file)
    size_got(what, v)

# a member's byte count, read off its open handle
def file_size(+path: String) -> IO(U32):
  do IO<U32>:
    opened : Result<&1, &1, U32 & String, File> <- File.open(path, "r")
    file : File <- open_got(path, opened)
    r : File & Result<&1, &1, U32 & String, U32> <- File.size(file)
    size_close(path, r)

type Chunk is Type:
  Chunk{file: File, a: Array<U32>, n: U32}

def file_read_got(what: String, r: File & Result<&1, &1, U32 & String, Array<U32> & U32>) -> IO(Chunk):
  (file, v) = r
  match v:
    case Done{(a, n)}:
      IO.pure(Chunk, Chunk{file, a, n})
    case Fail{e}:
      do IO<Chunk>:
        Unit <- File.close(file)
        Unit <- fail(what, e)
        IO.die(Chunk, 1, "unreachable")

def file_write_got(what: String, r: File & Array<U32> & Result<&1, &1, U32 & String, Unit>) -> IO(File):
  (file, a, v) = r
  match v:
    case Done{u}:
      do IO<File>:
        Unit <- drop(a)
        return file
    case Fail{e}:
      do IO<File>:
        Unit <- drop(a)
        Unit <- File.close(file)
        Unit <- fail(what, e)
        IO.die(File, 1, "unreachable")

def append(+path: String, a: Array<U32>, +header_n: U32, +input: String, +pad_n: U32, first: Bool) -> IO(Unit):
  do IO<Unit>:
    r : Array<U32> & Result<&1, &1, U32 & String, Unit> <- append_raw(path, a, header_n, input, pad_n, W.b2u(first))
    a2 : Array<U32> <- wr_done(path, r)
    drop(a2)


def sink_write(+path: String, file: File, st: W.Sink) -> IO(File):
  match st:
    case W.Sink{a, cap, pos}:
      do IO<File>:
        r : File & Array<U32> & Result<&1, &1, U32 & String, Unit> <- file_write_raw(file, a, 0, pos)
        file_write_got(path, r)
