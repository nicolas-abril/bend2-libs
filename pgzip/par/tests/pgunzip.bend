# gunzip through the parallel decoder (run.bend): IN decoded to OUT ("-":
# not written), for a target of TOUT KiB of output a region, K regions a
# batch. Usage: pgunzip IN OUT TOUT K
import Base
import ../../../byte-words/io.bend as WIO
import ../../../gzip-frame/reader.bend as Rr
import ../chain.bend as C
import ../run.bend as R
import ./seqd.bend as Sq

def put1(w: Bool, +out: String, a: Array<U32>, +start: U32, +n: U32) -> IO(Unit):
  match w:
    case True{}:
      IO.bind(Array<U32>, Unit, WIO.append_at(out, a, start, n), b => IO.pure(Unit, Unit{}))
    case False{}:
      IO.pure(Unit, Unit{})

def emit(xs: List<&1, C.Oc>, +w: Bool, +out: String) -> IO(Unit):
  match xs:
    case Nil{}:
      IO.pure(Unit, Unit{})
    case Con{C.Oc{a, start, n}, t}:
      IO.bind(Unit, Unit, put1(w, out, a, start, n), u => emit(t, w, out))

def fin_st(st: Rr.Rs) -> String:
  match st:
    case Rr.RDone{}:
      "done"
    case Rr.RBadCrc{}:
      "bad crc"
    case Rr.RBadSize{}:
      "bad size"
    case Rr.RBadData{}:
      "bad data"
    case _:
      "stopped"

def more_(st: Rr.Rs) -> Rr.Rs & Bool:
  match st:
    case Rr.RGo{}:
      (Rr.RGo{}, True{})
    case r:
      (r, False{})

def step(n: R.Nx, +w: Bool, +out: String, k: R.Pz -> Rr.Rs -> IO(Unit)) -> IO(Unit):
  match n:
    case R.Nx{xs, z, st}:
      IO.bind(Unit, Unit, emit(xs, w, out), u => k(z, st))

# the reads of a step done
def read1(r: R.Pw & U32 & U32, +path: String, k: R.Sp -> IO(Unit)) -> IO(Unit):
  (w, p, n) = r
  IO.bind(Array<U32>, Unit, WIO.fill_at(path, p, R.view(), 0, n), a => k(R.fed(w, a)))

def reads(f: Nat, s: R.Sp, +path: String, k: R.Nx -> IO(Unit)) -> IO(Unit):
  match f, s:
    case f, R.SOut{n}:
      k(n)
    case 0n, R.SIn{w}:
      IO.print("read limit")
    case 1n+g, R.SIn{w}:
      read1(R.want(w), path, s2 => reads(g, s2, path, k))

def loop(f: Nat, go: Rr.Rs & Bool, z: R.Pz, +i: String, +w: Bool, +out: String) -> IO(Unit):
  match f, go:
    case 0n, b:
      IO.print("step limit")
    case 1n+g, (st, False{}):
      IO.print(fin_st(st))
    case 1n+g, (st, True{}):
      reads(8n, R.next(z), i, n => step(n, w, out, z2 => s2 => loop(g, more_(s2), z2, i, w, out)))

def put0(w: Bool, +o: String) -> IO(Unit):
  match w:
    case True{}:
      IO.bind(Array<U32>, Unit, WIO.write(o, Array.new(U32, 0n, 0), 0, 0), b => IO.pure(Unit, Unit{}))
    case False{}:
      IO.pure(Unit, Unit{})

def begin(+m: U32, +i: String, +o: String, +tout: U32, +k: U32) -> IO(Unit):
  +w = Bool.not(String.eq(o, "-"))
  IO.bind(Unit, Unit, put0(w, o), u => loop(U32.to_nat(4000000000), (Rr.RGo{}, True{}), R.start(m, tout, k), i, w, o))

# one thread, or a small input: gzip-frame's reader, window by window
def pick_run(seq: Bool, +m: U32, +i: String, +o: String, +tout: U32, +k: U32) -> IO(Unit):
  match seq:
    case True{}:
      Sq.run(m, i, o)
    case False{}:
      begin(m, i, o, tout, k)

def num(m: Maybe<&2, U32>) -> U32:
  match m:
    case None{}:
      0
    case Some{x}:
      x

def main_args(args: List<String>) -> IO(Unit):
  match args:
    case Con{p, Con{+i, Con{+o, Con{+k, Con{+n, t}}}}}:
      IO.bind(U32, Unit, WIO.file_size(i), +r => IO.bind(U32, Unit, IO.thread_count(), n2 => pick_run(U32.is_eq(n2, 1) || U32.is_lt(r, 262144), r, i, o, (num(U32.read(k)) << 10n : U32), num(U32.read(n)))))
    case _:
      IO.print("usage: pgunzip IN OUT TOUT K")

def main() -> IO(Unit):
  IO.bind(List<String>, Unit, IO.args(), args => main_args(args))
