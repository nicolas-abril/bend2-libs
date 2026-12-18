# NOT PROVED YET (PAR-PLAN.md lists what is): nothing outside pgzip may use it.
# run.bend's decoder as a list function, for the law par_complete
# (PAR-PLAN.md 1): dec(z, tout, k) starts run.bend's decoder on z's bytes
# (start(|z|, tout, k)) and steps it (next), answering each read it asks for
# (want: n bytes from byte p) with z's bytes there in a view of run.bend's
# size, zeros past them, as the tool's I/O loop does (par/tests/pgunzip.bend:
# WIO.fill_at(path, p, R.view(), 0, n)), until a step's status is not RGo.
# It gives the bytes put out, in order, and that status; RGo if the fuel ran
# out. The fuel is the caller's in run.bend; here it is computed from |z|
# and k: at most k reads a step (a batch's regions: run.bend's nreg,
# at most k (k = 0 is 1) and never more than the input's ceil(|z| / cs), so
# no position wraps), and 2 fuel_of(|z|) + k steps (fuel_of(|z|) = 65538 |z|
# + 8 bounds the chain's steps, as for adv; a step that is not one of those
# passes 256 regions, or reads a batch, and each batch moves on by at least
# cs >= 64 KiB).
import Base
import ../../gzip-frame/reader.bend as Rr
import ../../deflate/wdrive.bend as Wd
import ../../byte-words/lists.bend as BL
import ./chain.bend as C
import ./run.bend as R

def gb_acc(g: Wd.Gb) -> List<&2, U32>:
  match g:
    case Wd.Gb{a, acc}:
      acc

# the bytes a step put out, newest first, onto acc
def oc_onto(xs: List<&1, C.Oc>, acc: List<&2, U32>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      acc
    case Con{C.Oc{a, +s, +n}, t}:
      oc_onto(t, gb_acc(Wd.get_bytes(U32.to_nat(n), Wd.Gb{a, acc}, s)))

# z's n bytes from byte p, in a view as run.bend makes it
def slice(+z: List<&2, U32>, +p: U32, +n: U32) -> Array<U32>:
  Wd.put_bytes(List.take(&2, U32, List.drop(&2, U32, z, U32.to_nat(p)), U32.to_nat(n)), R.view(), 0)

def ask(r: R.Pw & U32 & U32, +z: List<&2, U32>) -> R.Sp:
  (w, p, n) = r
  R.fed(w, slice(z, p, n))

# a step's reads, at most f of them
def reads(f: Nat, s: R.Sp, +z: List<&2, U32>) -> R.Sp:
  match f, s:
    case f, R.SOut{x}:
      R.SOut{x}
    case 0n, R.SIn{w}:
      R.SIn{w}
    case 1n+g, R.SIn{w}:
      reads(g, ask(R.want(w), z), z)

# steps, at most f of them, g reads each; acc: the bytes so far, newest first
def dec_go(f: Nat, s: R.Sp, +z: List<&2, U32>, +g: Nat, acc: List<&2, U32>) -> List<&2, U32> & Rr.Rs:
  match f, s:
    case 0n, s:
      (List.reverse(&2, U32, acc), Rr.RGo{})
    case 1n+h, R.SIn{w}:
      (List.reverse(&2, U32, acc), Rr.RGo{})
    case 1n+h, R.SOut{R.Nx{xs, p, st}}:
      match st:
        case Rr.RGo{}:
          dec_go(h, reads(g, R.next(p), z), z, g, oc_onto(xs, acc))
        case r:
          (List.reverse(&2, U32, oc_onto(xs, acc)), r)

# the reads a step may ask for: a batch's regions, at most k (k = 0 is 1;
# run.bend's nreg also caps them at ceil(|z| / cs))
def dec_rf(+k: U32) -> Nat:
  Nat.add(2n, U32.to_nat(k))

# the steps
def dec_sf(+z: List<&2, U32>, +k: U32) -> Nat:
  +f = R.fuel_of(R.Cf{BL.len(z), 0, k})
  Nat.add(Nat.add(f, f), U32.to_nat(k))

# Exported: the decoder over z, a target of tout bytes of output a region,
# k regions a batch: the bytes put out and the last status
def dec(+z: List<&2, U32>, +tout: U32, +k: U32) -> List<&2, U32> & Rr.Rs:
  dec_go(dec_sf(z, k), reads(dec_rf(k), R.next(R.start(BL.len(z), tout, k)), z), z, dec_rf(k), [])
