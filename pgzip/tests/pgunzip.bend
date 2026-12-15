# gunzip through the parallel decoder (chain.bend): IN decoded to OUT
# ("-": not written). The batches are plan.bend's, each from what the one
# before gave, for a target of TOUT KiB of output a region, 2^K regions each.
# Usage: pgunzip IN OUT TOUT K
import Base
import ../../byte-words/io.bend as WIO
import ../../byte-words/words.bend as Words
import ../../gzip-frame/reader.bend as Rr
import ../chain.bend as C
import ../plan.bend as Pl
import ../../deflate/deflate.bend as D

# what a run is given: paths, the input's bytes, a region's and a view's
# bytes past its stop, 2^k regions
type Cf is Data:
  Cf{path: String, out: String, size: U32, cs: U32, look: U32, k: Nat}

# cs for one batch
def cf_set(+cf: Cf, +c: U32) -> Cf:
  match cf:
    case Cf{path, out, size, cs, look, k}:
      Cf{path, out, size, c, look, k}

# the output windows: 2 MiB
def depth() -> Nat:
  19n

def lim() -> U32:
  2097136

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
      IO.bind(Unit, Unit, emit(t, w, out), u => put1(w, out, a, start, n))

# a region at input byte p (a multiple of 4)
def region(+cf: Cf, +p: U32) -> IO(C.Rg):
  match cf:
    case Cf{path, out, size, cs, look, k}:
      +left = D.pick(U32.is_lt(p, size), (size - p : U32), 0)
      +n = D.pick(U32.is_lt((cs + look : U32), left), (cs + look : U32), left)
      +s = D.pick(U32.is_lt(cs, left), cs, 0)
      IO.bind(Array<U32>, C.Rg, WIO.fill_at(path, D.pick(U32.is_eq(left, 0), 0, p), Array.new(U32, Words.depth_for(((cs + look + 64) >> 2n : U32)), 0), 0, n), a => IO.pure(C.Rg, C.Rg{a, n, p, 0, (s << 3n : U32)}))

def cf_path(+cf: Cf) -> String:
  match cf:
    case Cf{path, out, size, cs, look, k}:
      path

def cf_out(+cf: Cf) -> String:
  match cf:
    case Cf{path, out, size, cs, look, k}:
      out

def cf_size(+cf: Cf) -> U32:
  match cf:
    case Cf{path, out, size, cs, look, k}:
      size

def cf_cs(+cf: Cf) -> U32:
  match cf:
    case Cf{path, out, size, cs, look, k}:
      cs

def cf_look(+cf: Cf) -> U32:
  match cf:
    case Cf{path, out, size, cs, look, k}:
      look

def cf_k(+cf: Cf) -> Nat:
  match cf:
    case Cf{path, out, size, cs, look, k}:
      k

def regions(k: Nat, +cf: Cf, +p: U32) -> IO(C.Rt):
  match k:
    case 0n:
      IO.bind(C.Rg, C.Rt, region(cf, p), r => IO.pure(C.Rt, C.RLeaf{r}))
    case 1n+j:
      +i = j
      IO.bind(C.Rt, C.Rt, regions(i, cf, p), l => IO.bind(C.Rt, C.Rt, regions(i, cf, (p + U32.shln(cf_cs(cf), i) : U32)), r => IO.pure(C.Rt, C.RNode{l, r})))

def outs(c: C.Ch) -> List<&1, C.Oc> & C.Ch:
  match c:
    case C.Ch{rd, em, out}:
      (out, C.Ch{rd, em, []})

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

def fin_take(t: Array<U32> & U32 & Rr.Rd, st: Rr.Rs, +em: U32, +w: Bool, +out: String) -> IO(Unit):
  (a, pos, r) = t
  IO.bind(Unit, Unit, put1(w, out, a, em, (pos - em : U32)), u => IO.print(fin_st(st)))

def last(c: C.Ch, +w: Bool, +out: String) -> IO(Unit):
  match c:
    case C.Ch{rd, +em, xs}:
      match rd:
        case Rr.Rd{z, crc, cnt, total, from, at, eof, st}:
          IO.bind(Unit, Unit, emit(xs, w, out), u => fin_take(Rr.take(Rr.Rd{z, crc, cnt, total, from, at, eof, Rr.RGo{}}), st, em, w, out))

def ended(p: C.Pp) -> C.Ch:
  match p:
    case C.Pp{c, q, at, go}:
      c

def step(r: List<&1, C.Oc> & C.Ch, +out: String, +w: Bool, k: C.Ch -> IO(Unit)) -> IO(Unit):
  (xs, c) = r
  IO.bind(Unit, Unit, emit(xs, w, out), u => k(c))

# the keys found among the regions
def found(xs: List<&1, C.Sx>, +nf: Nat, +ne: Nat, acc: List<&1, C.Sx>) -> List<&1, C.Sx> & Pl.Found:
  match xs:
    case Nil{}:
      (List.reverse(&1, C.Sx, acc), Pl.Found{ne, nf})
    case Con{C.SNone{}, t}:
      found(t, nf, 1n+ne, Con{C.SNone{}, acc})
    case Con{C.SGot{x, inb, key}, t}:
      found(t, 1n+nf, 1n+ne, Con{C.SGot{x, inb, key}, acc})

# the output so far
def total(c: C.Ch) -> C.Ch & U32:
  match c:
    case C.Ch{Rr.Rd{z, crc, cnt, +tot, from, at, eof, st}, em, out}:
      (C.Ch{Rr.Rd{z, crc, cnt, tot, from, at, eof, st}, em, out}, tot)

# a batch under way: SPEC or not, its input from byte p to p2, its
# regions decoded, the keys found
type Bt is Type:
  Bt{spec: Bool, p: U32, p2: U32, xs: List<&1, C.Sx>, fd: Pl.Found}

# the loop's state: the planner's, what the batch before the one under way
# gave, the output's end
type Lp is Data:
  Lp{st: Pl.PSt, sn: Pl.Seen, tot: U32}

def fuel_of(+cf: Cf) -> Nat:
  Nat.add(8n, Nat.mul(U32.to_nat(65538), U32.to_nat(cf_size(cf))))

# the chain through one batch
def run(spec: Bool, xs: List<&1, C.Sx>, c: C.Ch, +fuel: Nat, +p2: U32) -> C.Ch:
  match spec:
    case True{}:
      C.chain(U32.to_nat(64), fuel, xs, c, lim(), depth())
    case False{}:
      ended(C.adv(fuel, C.adv_go(C.place(c), (p2 << 3n : U32)), lim(), depth(), (p2 << 3n : U32)))

# the chain through this batch while the next one's regions are decoded
def both(+spec: Bool, xs: List<&1, C.Sx>, c: C.Ch, +fuel: Nat, +p2: U32, t: C.Rt) -> C.Ch & C.St:
  a b = run(spec, xs, c, fuel, p2) C.specs(t, lim(), depth())
  (a, b)

# a batch's counts
def seen(+spec: Bool, +p: U32, +p2: U32, +o: Nat) -> Pl.Seen:
  Pl.Seen{spec, U32.to_nat((p2 - p : U32)), o, 0n, o}

def after2(r: C.Ch & U32, n: List<&1, C.Sx> & Pl.Found, +cf: Cf, +st: Pl.PSt, +spec: Bool, +p: U32, +p2: U32, +tot0: U32, +spec2: Bool, +p3: U32, k: C.Ch -> Bt -> Lp -> IO(Unit)) -> IO(Unit):
  (c, +tot) = r
  (xs, fd) = n
  step(outs(c), cf_out(cf), Bool.not(String.eq(cf_out(cf), "-")), c2 => k(c2, Bt{spec2, p2, p3, xs, fd}, Lp{st, seen(spec, p, p2, U32.to_nat((tot - tot0 : U32))), tot}))

def after(r: C.Ch & C.St, +cf: Cf, +st: Pl.PSt, +spec: Bool, +p: U32, +p2: U32, +tot0: U32, +spec2: Bool, +p3: U32, k: C.Ch -> Bt -> Lp -> IO(Unit)) -> IO(Unit):
  (c, t) = r
  after2(total(c), found(C.st_list(t, []), 0n, 0n, []), cf, st, spec, p, p2, tot0, spec2, p3, k)

# the next batch's regions, none past the input or in a SEQ batch
def input(spec: Bool, +cf: Cf, +p: U32) -> IO(C.Rt):
  match spec:
    case True{}:
      regions(cf_k(cf), cf, p)
    case False{}:
      IO.pure(C.Rt, C.RLeaf{C.Rg{Array.new(U32, 0n, 0), 0, 0, 0, 0}})

def go(b: Bt, s: Pl.Step, c: C.Ch, +cf: Cf, +tot0: U32, k: C.Ch -> Bt -> Lp -> IO(Unit)) -> IO(Unit):
  match b, s:
    case Bt{+spec, +p, +p2, xs, fd}, Pl.Step{+bt, +st}:
      +cs = U32.from_nat(Pl.Batch.cs(bt))
      +spec2 = Pl.Batch.spec(bt) && U32.is_lt(p2, cf_size(cf))
      IO.bind(C.Rt, Unit, input(spec2, cf_set(cf, cs), p2), t => after(both(spec, xs, c, fuel_of(cf), p2, t), cf, st, spec, p, p2, tot0, spec2, (p2 + U32.shln(cs, cf_k(cf)) : U32), k))

def bt_fd(b: Bt) -> Bt & Pl.Found:
  match b:
    case Bt{spec, p, p2, xs, +fd}:
      (Bt{spec, p, p2, xs, fd}, fd)

def bt_end(b: Bt, +size: U32) -> Bt & Bool:
  match b:
    case Bt{spec, +p, p2, xs, fd}:
      (Bt{spec, p, p2, xs, fd}, U32.is_le(size, p))

def turn(r: Bt & Pl.Found, l: Lp, c: C.Ch, +cf: Cf, +t16: Nat, k: C.Ch -> Bt -> Lp -> IO(Unit)) -> IO(Unit):
  (b, fd) = r
  match l:
    case Lp{st, sn, tot}:
      go(b, Pl.plan(t16, st, sn, fd), c, cf, tot, k)

# an input of at most a batch's least goes through the chain alone
def loop(f: Nat, c: C.Ch, +cf: Cf, b: Bt & Bool, l: Lp, +t16: Nat) -> IO(Unit):
  match f, b:
    case 0n, b:
      IO.print("step limit")
    case 1n+g, (b, True{}):
      last(ended(C.adv(fuel_of(cf), C.adv_go(C.place(c), 4294967295), lim(), depth(), 4294967295)), Bool.not(String.eq(cf_out(cf), "-")), cf_out(cf))
    case 1n+g, (b, False{}):
      turn(bt_fd(b), l, c, cf, t16, c2 => b2 => l2 => loop(g, c2, cf, bt_end(b2, cf_size(cf)), l2, t16))

def put0(w: Bool, +o: String) -> IO(Unit):
  match w:
    case True{}:
      IO.bind(Array<U32>, Unit, WIO.write(o, Array.new(U32, 0n, 0), 0, 0), b => IO.pure(Unit, Unit{}))
    case False{}:
      IO.pure(Unit, Unit{})

def begin(r: Array<U32> & U32, +i: String, +o: String, +tout: U32, +k: Nat) -> IO(Unit):
  (a, n) = r
  +m = n
  +w = Bool.not(String.eq(o, "-"))
  IO.bind(Unit, Unit, put0(w, o), u => loop(U32.to_nat(1000000), C.start(a, m, depth()), Cf{i, o, m, 0, 196608, k}, (Bt{True{}, 0, 0, [], Pl.NoFound{}}, U32.is_le(m, 65536)), Lp{Pl.init(), Pl.NoSeen{}, 0}, Nat.mul(U32.to_nat(tout), 16n)))

def num(m: Maybe<&2, U32>) -> U32:
  match m:
    case None{}:
      0
    case Some{x}:
      x

def main_args(args: List<String>) -> IO(Unit):
  match args:
    case Con{p, Con{+i, Con{+o, Con{+k, Con{+n, t}}}}}:
      IO.bind(Array<U32> & U32, Unit, WIO.read(i), r => begin(r, i, o, (num(U32.read(k)) << 10n : U32), U32.to_nat(num(U32.read(n)))))
    case _:
      IO.print("usage: pgunzip IN OUT TOUT K")

def main() -> IO(Unit):
  IO.bind(List<String>, Unit, IO.args(), args => main_args(args))
