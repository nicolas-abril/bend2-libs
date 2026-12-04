# gralha-ustar's file effects: the archive written, listed and extracted
# against real files. The format itself (headers, the bounded batch
# source, header_at) is ustar.bend, which does no IO, so code and proofs
# that never touch a file import no foreign effects.
import Base
import ../byte-words/words.bend as Words
import ../byte-words/io.bend as WIO
import ./ustar.bend as U

def say(verbose: Bool, line: String) -> IO(Unit):
  match verbose:
    case True{}:
      IO.print_err(line)
    case False{}:
      IO.pure(Unit, Unit{})

# Create
# ------

# The bounded gzip source. Metadata is collected once, then the logical tar
# stream is produced into fixed batches without constructing a whole archive.
def manifest(names: List<&2, String>, +verbose: Bool) -> IO(List<&1, U.Tm>):
  match names:
    case Nil{}:
      IO.pure(List<&1, U.Tm>, [])
    case Con{h, t}:
      +name = h
      do IO<List<&1, U.Tm>>:
        size : U32 <- WIO.file_size(name)
        Unit <- say(verbose, "a " ++ name)
        rest : List<&1, U.Tm> <- manifest(t, verbose)
        return U.Tm{name, size} <> rest

# At most 4096 command-line words enter the parser. A batch can therefore cross
# every member header, body, and padding run without an artificial early flush.
def fill(fuel: Nat, more: Bool, src: U.Gsrc, ob: Words.Sink, +limit: U32) -> IO(U.Bt):
  match fuel, more, src, ob:
    case f, m, U.GDone{}, out:
      IO.pure(U.Bt, U.Bt{U.GDone{}, out, True{}})
    case f, False{}, s, out:
      IO.pure(U.Bt, U.Bt{s, out, False{}})
    case 0n, True{}, s, out:
      IO.pure(U.Bt, U.Bt{s, out, False{}})
    case 1n+p, True{}, U.GFiles{Nil{}}, out:
      fill(p, True{}, U.GZero{1024}, out, limit)
    case 1n+p, True{}, U.GFiles{Con{U.Tm{name, size}, rest}}, Words.Sink{a, cap, pos}:
      +nm = name
      +sz = size
      +pp = pos
      +next = (pp + 512 : U32)
      fill(p, U32.is_lt(next, limit), U.GData{nm, sz, 0, rest}, Words.put_str(U.header(nm, sz), Words.Sink{a, cap, pp}), limit)
    case 1n+p, True{}, U.GData{name, size, at, rest}, Words.Sink{a, cap, pos}:
      +nm = name
      +sz = size
      +aa = at
      +pp = pos
      +take = U.pick(U32.is_lt((sz - aa : U32), (limit - pp : U32)), (sz - aa : U32), (limit - pp : U32))
      +next_at = (aa + take : U32)
      +next_pos = (pp + take : U32)
      do IO<U.Bt>:
        a2 : Array<U32> <- WIO.fill_at(nm, aa, a, pp, take)
        fill(p, U32.is_lt(next_pos, limit), U.gs_data_next(nm, sz, next_at, rest, U32.is_eq(next_at, sz)), Words.Sink{a2, cap, next_pos}, limit)
    case 1n+p, True{}, U.GPad{rest, left}, Words.Sink{a, cap, pos}:
      +ll = left
      +pp = pos
      +take = U.pick(U32.is_lt(ll, (limit - pp : U32)), ll, (limit - pp : U32))
      +next_left = (ll - take : U32)
      +next_pos = (pp + take : U32)
      fill(p, U32.is_lt(next_pos, limit), U.gs_pad_next(rest, next_left, U32.is_eq(next_left, 0)), Words.Sink{a, cap, next_pos}, limit)
    case 1n+p, True{}, U.GZero{left}, Words.Sink{a, cap, pos}:
      +ll = left
      +pp = pos
      +take = U.pick(U32.is_lt(ll, (limit - pp : U32)), ll, (limit - pp : U32))
      +next_left = (ll - take : U32)
      +next_pos = (pp + take : U32)
      fill(p, U32.is_lt(next_pos, limit), U.gs_zero_next(next_left, U32.is_eq(next_left, 0)), Words.Sink{a, cap, next_pos}, limit)

# The plain create path writes one member at a time. Headers stay in Bend;
# the effect only transfers their packed words and copies the file into the
# ordered sink, so member contents never enter the growing archive Array.
def stream_ob(+out: String, +input: String, +pad: U32, first: Bool, st: Words.Sink) -> IO(Unit):
  match st:
    case Words.Sink{a, cap, pos}:
      WIO.append(out, a, pos, input, pad, first)

def stream_member(+out: String, +name: String, +size: U32, first: Bool) -> IO(Unit):
  stream_ob(out, name, U.padding(size), first, Words.put_str(U.header(name, size), Words.sink_new()))

def stream_end(+out: String, first: Bool) -> IO(Unit):
  stream_ob(out, "", 0, first, Words.put_zeros(Words.sink_new(), 1024))

def create_stream(names: List<&2, String>, +verbose: Bool, +out: String, first: Bool) -> IO(Unit):
  match names:
    case Nil{}:
      stream_end(out, first)
    case Con{h, t}:
      +name = h
      do IO<Unit>:
        size : U32 <- WIO.file_size(name)
        Unit <- say(verbose, "a " ++ name)
        Unit <- stream_member(out, name, size, first)
        create_stream(t, verbose, out, False{})

# List and extract
# ----------------

def tar_write(a: Array<U32>, +name: String, +off: U32, +size: U32, verbose: Bool, dir: Bool) -> IO(Array<U32>):
  match dir:
    case True{}:
      do IO<Array<U32>>:
        Unit <- IO.print_err("tar: skipping directory " ++ name ++ " (no mkdir)")
        return a
    case False{}:
      do IO<Array<U32>>:
        Unit <- say(verbose, "x " ++ name)
        WIO.write(name, a, (off + 512 : U32), size)

def tar_emit(a: Array<U32>, +name: String, +off: U32, +size: U32, kind: U32, extract: Bool, verbose: Bool) -> IO(Array<U32>):
  match extract:
    case False{}:
      do IO<Array<U32>>:
        Unit <- IO.print(name)
        return a
    case True{}:
      tar_write(a, name, off, size, verbose, U32.is_eq(kind, 53))

# walks the entries; fuel bounds the loop by the archive's block count
def walk_loop(fuel: Nat, h: U.Hdr, +n: U32, +extract: Bool, +verbose: Bool) -> IO(Unit):
  match fuel, h:
    case 0n, k:
      IO.pure(Unit, Unit{})
    case 1n+p, U.Hdr{a, name, size, kind, off, end}:
      match end:
        case True{}:
          WIO.drop(a)
        case False{}:
          +sz = size
          +o = off
          do IO<Unit>:
            a2 : Array<U32> <- tar_emit(a, name, o, sz, kind, extract, verbose)
            walk_loop(p, U.header_at(a2, (o + 512 + sz + U.padding(sz) : U32), n), n, extract, verbose)

def walk(r: Array<U32> & U32, extract: Bool, verbose: Bool) -> IO(Unit):
  (a, n) = r
  +nn = n
  walk_loop(U32.to_nat((nn / 512 + 1 : U32)), U.header_at(a, 0, nn), nn, extract, verbose)

# Plain archives are listed one header at a time. Payload ranges are skipped by
# advancing the pread offset, so a one-file 64 MiB archive reads 512 bytes rather
# than materializing all 64 MiB. Gzip still uses the decoder.
type Ls is Type:
  LRead{file: File, a: Array<U32>, n: U32, off: U32}
  LHdr{file: File, h: U.Hdr, off: U32}

def ls_read(r: WIO.Chunk, +off: U32) -> Ls:
  match r:
    case WIO.Chunk{file, a, n}:
      LRead{file, a, n, off}

def list_stream_close(st: Ls) -> IO(Unit):
  match st:
    case LRead{file, a, n, off}:
      do IO<Unit>:
        Unit <- WIO.drop(a)
        File.close(file)
    case LHdr{file, U.Hdr{a, name, size, kind, hoff, end}, off}:
      do IO<Unit>:
        Unit <- WIO.drop(a)
        File.close(file)

def list_stream_loop(fuel: Nat, st: Ls, +path: String, +n: U32) -> IO(Unit):
  match fuel, st:
    case 0n, r:
      list_stream_close(r)
    case 1n+p, LRead{file, a, got, off}:
      +nn = got
      list_stream_loop(p, LHdr{file, U.header_at(a, 0, nn), off}, path, n)
    case 1n+p, LHdr{file, U.Hdr{a, name, size, kind, hoff, end}, off}:
      match end:
        case True{}:
          do IO<Unit>:
            Unit <- WIO.drop(a)
            File.close(file)
        case False{}:
          +sz = size
          +next = (off + 512 + sz + U.padding(sz) : U32)
          do IO<Unit>:
            Unit <- IO.print(name)
            Unit <- WIO.drop(a)
            raw : File & Result<&1, &1, U32 & String, Array<U32> & U32> <- WIO.file_read_at_raw(file, next, 512)
            chunk : WIO.Chunk <- WIO.file_read_got(path, raw)
            list_stream_loop(p, ls_read(chunk, next), path, n)

# lists the archive in file (n bytes) to stdout, given its first chunk:
# a, read at offset 0, got bytes long; only the headers are read
def list_file(file: File, a: Array<U32>, +got: U32, +path: String, +n: U32) -> IO(Unit):
  list_stream_loop(U32.to_nat((n / 256 + 4 : U32)), LHdr{file, U.header_at(a, 0, got), 0}, path, n)
