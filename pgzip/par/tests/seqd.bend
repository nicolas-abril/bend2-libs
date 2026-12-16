# gunzip through the one-pass reader (reader.bend): IN decoded to OUT,
# window by window. Usage: bend gunzip_window.bend -- IN OUT [D]
import Base
import ../../../byte-words/io.bend as WIO
import ../../../gzip-frame/reader.bend as Rr

# where the output bytes have been taken to, the input window's file
# offset, and its capacity in bytes
type Ts is Data:
  Ts{taken: U32, base: U32, cin: U32}

def pick(c: Bool, a: U32, b: U32) -> U32:
  match c:
    case True{}:
      a
    case False{}:
      b

# the reader's status as two flags (full, more input wanted) and a message
def flags(r: Rr.Rd) -> Rr.Rd & Bool & Bool & String:
  match r:
    case Rr.Rd{z, crc, cnt, total, from, at, eof, st}:
      match st:
        case Rr.RFull{}:
          (Rr.Rd{z, crc, cnt, total, from, at, eof, Rr.RFull{}}, True{}, False{}, "full")
        case Rr.RIn{}:
          (Rr.Rd{z, crc, cnt, total, from, at, eof, Rr.RIn{}}, False{}, True{}, "in")
        case Rr.RGo{}:
          (Rr.Rd{z, crc, cnt, total, from, at, eof, Rr.RGo{}}, False{}, False{}, "go")
        case Rr.RDone{}:
          (Rr.Rd{z, crc, cnt, total, from, at, eof, Rr.RDone{}}, False{}, False{}, "done")
        case Rr.RBadCrc{}:
          (Rr.Rd{z, crc, cnt, total, from, at, eof, Rr.RBadCrc{}}, False{}, False{}, "bad crc")
        case Rr.RBadSize{}:
          (Rr.Rd{z, crc, cnt, total, from, at, eof, Rr.RBadSize{}}, False{}, False{}, "bad size")
        case Rr.RBadData{}:
          (Rr.Rd{z, crc, cnt, total, from, at, eof, Rr.RBadData{}}, False{}, False{}, "bad data")

def emit_if(no: Bool, a: Array<U32>, +ps: U32, r2: Rr.Rd, +taken: U32, +out: String, k: Array<U32> & U32 & Rr.Rd -> IO(Unit)) -> IO(Unit):
  match no:
    case True{}:
      k((a, ps, r2))
    case False{}:
      IO.bind(Array<U32>, Unit, WIO.append_at(out, a, taken, (ps - taken : U32)), a2 => k((a2, ps, r2)))

def emit_io(t: Array<U32> & U32 & Rr.Rd, +taken: U32, +out: String, k: Array<U32> & U32 & Rr.Rd -> IO(Unit)) -> IO(Unit):
  (a, pos, r2) = t
  +ps = pos
  emit_if(String.eq(out, "-"), a, ps, r2, taken, out, k)

# the window's bytes written: the reader and where its bytes were taken to
def fin(x: Array<U32> & U32 & Rr.Rd, +base: U32, +cin: U32) -> Rr.Rd & Ts:
  (a2, ps, r2) = x
  (Rr.put(a2, r2), Ts{ps, base, cin})

def feed2(t: Array<U32> & U32 & U32 & Rr.Rd, +taken: U32, +base: U32, +path: String, +size: U32, +lim: U32, +cin: U32, k: Rr.Rd & Ts -> IO(Unit)) -> IO(Unit):
  (a, n, p, r) = t
  +nn = n
  +left = (size - base - nn : U32)
  +roomi = (cin - 16 - nn : U32)
  +kk = pick(U32.is_lt(left, roomi), left, roomi)
  IO.bind(Array<U32>, Unit, WIO.fill_at(path, (base + nn : U32), a, nn, kk), a2 => k((Rr.more(Rr.fed(a2, (nn + kk : U32), U32.is_eq((base + nn + kk : U32), size), r), lim), Ts{taken, base, cin})))

def feed(c: Rr.Rd & U32, +taken: U32, +base: U32, +path: String, +size: U32, +lim: U32, +cin: U32, k: Rr.Rd & Ts -> IO(Unit)) -> IO(Unit):
  (r, s) = c
  +ss = s
  feed2(Rr.take_in(r), taken, (base + ss : U32), path, size, lim, cin, k)

def out_slide(r: Rr.Rd, +taken: U32, +base: U32, +lim: U32, +cin: U32) -> Rr.Rd & Ts:
  +keep = pick(U32.is_lt(32768, taken), (taken - 32768 : U32), 0)
  +s = (keep .&. 4294967292 : U32)
  (Rr.more(Rr.slide(r, s), lim), Ts{(taken - s : U32), base, cin})

def act2(full: Bool, inn: Bool, r: Rr.Rd, msg: String, +taken: U32, +base: U32, +path: String, +size: U32, +lim: U32, +cin: U32, k: Rr.Rd & Ts -> IO(Unit)) -> IO(Unit):
  match full, inn:
    case True{}, x:
      k(out_slide(r, taken, base, lim, cin))
    case False{}, True{}:
      feed(Rr.compact_in(r), taken, base, path, size, lim, cin, k)
    case False{}, False{}:
      IO.print(msg)

def act(f: Rr.Rd & Bool & Bool & String, +taken: U32, +base: U32, +path: String, +size: U32, +lim: U32, +cin: U32, k: Rr.Rd & Ts -> IO(Unit)) -> IO(Unit):
  (r, full, inn, msg) = f
  act2(full, inn, r, msg, taken, base, path, size, lim, cin, k)

def emit_ts(ts: Ts, t: Array<U32> & U32 & Rr.Rd, +out: String, k: (Array<U32> & U32 & Rr.Rd) -> U32 -> U32 -> IO(Unit)) -> IO(Unit):
  match ts:
    case Ts{taken, base, cin}:
      emit_io(t, taken, out, x => k(x, base, cin))

def act_ts(ts: Ts, f: Rr.Rd & Bool & Bool & String, +path: String, +size: U32, +lim: U32, k: Rr.Rd & Ts -> IO(Unit)) -> IO(Unit):
  match ts:
    case Ts{taken, base, cin}:
      act(f, taken, base, path, size, lim, cin, k)

# write the window's new bytes, then slide it (keeping 32 KiB) or feed the
# input, and go on
def loop(k: Nat, emit: Bool, t: Rr.Rd & Ts, +path: String, +size: U32, +out: String, +lim: U32) -> IO(Unit):
  match k, emit:
    case 0n, e:
      IO.print("step limit")
    case 1n+p, True{}:
      (r, ts) = t
      emit_ts(ts, Rr.take(r), out, x => b => c => loop(p, False{}, fin(x, b, c), path, size, out, lim))
    case 1n+p, False{}:
      (r, ts) = t
      act_ts(ts, flags(r), path, size, lim, u => loop(p, True{}, u, path, size, out, lim))

def put0if(no: Bool, +out: String) -> IO(Array<U32>):
  match no:
    case True{}:
      IO.pure(Array<U32>, Array.new(U32, 0n, 0))
    case False{}:
      WIO.write(out, Array.new(U32, 0n, 0), 0, 0)

def put0(+out: String) -> IO(Array<U32>):
  put0if(String.eq(out, "-"), out)

def run(+size: U32, +path: String, +out: String) -> IO(Unit):
  IO.bind(Array<U32>, Unit, put0(out), a0 => loop(Nat.add(Nat.mul(4n, U32.to_nat(size)), 8n), True{}, (Rr.more(Rr.start(Array.new(U32, 14n, 0), 0, U32.is_eq(size, 0), 18n), 1048560), Ts{0, 0, 65536}), path, size, out, 1048560))

def main_args(args: List<String>) -> IO(Unit):
  match args:
    case Con{p, Con{+i, Con{o, t}}}:
      IO.bind(U32, Unit, WIO.file_size(i), n => run(n, i, o))
    case _:
      IO.print("usage: gunzip_window IN OUT")

def main() -> IO(Unit):
  IO.bind(List<String>, Unit, IO.args(), args => main_args(args))
