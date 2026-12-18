# NOT PROVED YET (PAR-PLAN.md lists what is): nothing outside pgzip may use it.
# The trusted part of the parallel decoder's laws (par/LAWS-DRAFT.bend):
# what the tool's driver loop does with run.bend's decoder, as a relation
# over the input's bytes z. The loop is trusted, not proved, so it is kept
# this simple (its shape is at the end of this file): it answers each read
# the decoder asks for (want: n bytes from byte p) with z's bytes there in a
# fresh view (slice), writes the bytes each step puts out (oc_bytes), calls
# next while the status is RGo, and may stop at any time with an error (an
# I/O failure).
import Base
import ../../gzip-frame/reader.bend as Rr
import ../../deflate/wdrive.bend as Wd
import ../../byte-words/lists.bend as BL
import ./chain.bend as C
import ./run.bend as R

# z's n bytes from byte p, in a view as the loop reads them (fill_at into a
# fresh R.view(), from its byte 0)
def slice(+z: List<&2, U32>, +p: U32, +n: U32) -> Array<U32>:
  Wd.put_bytes(List.take(&2, U32, List.drop(&2, U32, z, U32.to_nat(p)), U32.to_nat(n)), R.view(), 0)

# a read answered with z's bytes
def ask(r: R.Pw & U32 & U32, +z: List<&2, U32>) -> R.Sp:
  (w, p, n) = r
  R.fed(w, slice(z, p, n))

def gb_acc(g: Wd.Gb) -> List<&2, U32>:
  match g:
    case Wd.Gb{a, acc}:
      acc

# the bytes of a step's pieces (each Oc: n bytes of a from byte s), newest
# first, onto acc
def oc_onto(xs: List<&1, C.Oc>, acc: List<&2, U32>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      acc
    case Con{C.Oc{a, +s, +n}, t}:
      oc_onto(t, gb_acc(Wd.get_bytes(U32.to_nat(n), Wd.Gb{a, acc}, s)))

# the bytes a step puts out, in order (as the loop writes its pieces)
def oc_bytes(xs: List<&1, C.Oc>) -> List<&2, U32>:
  List.reverse(&2, U32, oc_onto(xs, []))

def going(st: Rr.Rs) -> Bool:
  match st:
    case Rr.RGo{}:
      True{}
    case r:
      False{}

# the decoder's first step on z: tout bytes of output a region, k regions
# a batch
def begin(+z: List<&2, U32>, +tout: U32, +k: U32) -> R.Sp:
  R.next(R.start(BL.len(z), tout, k))

# how a drive ends: the decoder's last status (not RGo), or the driver failed
type End is Type:
  Stop{st: Rr.Rs}
  Failed{}

# A drive over z from the decoder's answer s: the bytes it writes (out) and
# how it ends (e).
type Drive<-z: List<&2, U32>, -s: R.Sp, -out: List<&2, U32>, -e: End> is Type:
  # a read, answered with z's bytes
  Read{w: R.Pw, hs: {s == R.SIn{w} : R.Sp}, d: Drive<z, ask(R.want(w), z), out, e>}
  # a step's bytes written; its status RGo: the next step
  Step{xs: List<&1, C.Oc>, p: R.Pz, hs: {s == R.SOut{R.Nx{xs, p, Rr.RGo{}}} : R.Sp}, o2: List<&2, U32>, d: Drive<z, R.next(p), o2, e>, ho: {out == List.append(&2, U32, oc_bytes(xs), o2) : List<&2, U32>}}
  # a step's bytes written; its status not RGo: the end
  Last{xs: List<&1, C.Oc>, p: R.Pz, st: Rr.Rs, hs: {s == R.SOut{R.Nx{xs, p, st}} : R.Sp}, hg: {going(st) == False{} : Bool}, ho: {out == oc_bytes(xs) : List<&2, U32>}, he: {e == Stop{st} : End}}
  # the driver failed (an I/O error), here or while writing the step before
  Cut{ho: {out == [] : List<&2, U32>}, he: {e == Failed{} : End}}

# what a drive wrote (got) and how it ended (e), against the file's output:
# all of it, and RDone, if it did not fail; a prefix of it if it did
type Right<-out: List<&2, U32>, -got: List<&2, U32>, -e: End> is Type:
  Whole{hg: {got == out : List<&2, U32>}, he: {e == Stop{Rr.RDone{}} : End}}
  Part{rest: List<&2, U32>, hg: {out == List.append(&2, U32, got, rest) : List<&2, U32>}, he: {e == Failed{} : End}}

# some drive over z from s ends without a failure
type Ends<-z: List<&2, U32>, -s: R.Sp> is Type:
  Ended{out: List<&2, U32>, st: Rr.Rs, d: Drive<z, s, out, Stop{st}>}

# The tool's loop, for the laws: nothing more than this (par/tests/pgunzip.bend
# is it plus test-only parts). i: the input's path (m: its size), o: the
# output's (created empty first); WIO = byte-words/io.bend, whose fill_at and
# append_at stop the program with an error on an I/O failure. Bend wants a
# decreasing recursion, so drive counts its calls down from a fuel f; the
# tool passes 2^47 (U64.up(47n, 1n): compiled Nats stop below 2^48), which
# no run lives to use up (a drive that did would be a failure, Cut, all the
# same).
#
#   def emit(xs: List<&1, C.Oc>, +o: String) -> IO(Unit):
#     match xs:
#       case Nil{}:
#         IO.pure(Unit, Unit{})
#       case Con{C.Oc{a, start, n}, t}:
#         IO.bind(Array<U32>, Unit, WIO.append_at(o, a, start, n), b => emit(t, o))
#
#   def read(r: R.Pw & U32 & U32, +i: String, k: R.Sp -> IO(Rr.Rs)) -> IO(Rr.Rs):
#     (w, p, n) = r
#     IO.bind(Array<U32>, Rr.Rs, WIO.fill_at(i, p, R.view(), 0, n), a => k(R.fed(w, a)))
#
#   def more(st: Rr.Rs, p: R.Pz, k: R.Sp -> IO(Rr.Rs)) -> IO(Rr.Rs):
#     match st:
#       case Rr.RGo{}:
#         k(R.next(p))
#       case r:
#         IO.pure(Rr.Rs, r)
#
#   def drive(f: Nat, s: R.Sp, +i: String, +o: String) -> IO(Rr.Rs):
#     match f, s:
#       case 0n, s:
#         IO.die(Rr.Rs, 1, "out of fuel")
#       case 1n+g, R.SIn{w}:
#         read(R.want(w), i, s2 => drive(g, s2, i, o))
#       case 1n+g, R.SOut{R.Nx{xs, p, st}}:
#         IO.bind(Unit, Rr.Rs, emit(xs, o), u => more(st, p, s2 => drive(g, s2, i, o)))
#
#   started as drive(U64.up(47n, 1n), R.next(R.start(m, tout, k)), i, o);
#   the exit status from the Rs it returns (0 only for RDone).
