# NOT PROVED YET (PAR-PLAN.md lists what is): nothing outside pgzip may use it.
# The parallel decoder's driver, a step at a time and pure: the caller does
# the reads. A step gives the bytes the chain put out, or asks for the next
# batch's input, a view a region (want, then fed); with the last view in, the
# batch read before is decoded in parallel while the chain goes through the
# one before that.
import Base
import ../../deflate/deflate.bend as D
import ../../gzip-frame/reader.bend as Rr
import ./chain.bend as C
import ../plan.bend as Pl

# what a run is given: the input's bytes, a view's bytes past its region's
# stop, the regions of a batch
type Cf is Data:
  Cf{size: U32, look: U32, k: U32}

# the output windows: 2 MiB
def depth() -> Nat:
  1n+C.E0()

def lim() -> U32:
  (U32.shln(4, 1n+C.E0()) - 16 : U32)

def cf_size(+cf: Cf) -> U32:
  match cf:
    case Cf{size, look, k}:
      size

def cf_look(+cf: Cf) -> U32:
  match cf:
    case Cf{size, look, k}:
      look

def cf_k(+cf: Cf) -> U32:
  match cf:
    case Cf{size, look, k}:
      k

# A region's bytes: the target output over the last ratio, in steps of 4
# KiB, at least 64 KiB; at most 384 KiB, so that every view fits 512 KiB
def unit4(+x: Nat) -> Nat:
  Pl.clamp(x, 16n, 96n)

def cs_of(+t16: Nat, bt: Pl.Batch) -> U32:
  match bt:
    case Pl.Batch{b, spec, beg, units, r16}:
      (U32.from_nat(unit4(Nat.div(Nat.div(t16, r16), 4096n))) << 12n : U32)

def outs(b: C.Cb) -> List<&1, C.Oc> & C.Cb:
  match b:
    case C.Cb{C.Ch{rd, em, out}, base}:
      (out, C.Cb{C.Ch{rd, em, []}, base})

# the keys found among the regions
def found(xs: List<&1, C.Sx>, +nf: Nat, +ne: Nat, acc: List<&1, C.Sx>) -> List<&1, C.Sx> & Pl.Found:
  match xs:
    case Nil{}:
      (List.reverse(&1, C.Sx, acc), Pl.Found{ne, nf})
    case Con{C.SNone{v}, t}:
      found(t, nf, 1n+ne, Con{C.SNone{v}, acc})
    case Con{C.SOn{s}, t}:
      found(t, nf, ne, acc)
    case Con{C.SGot{v, x, key}, t}:
      found(t, 1n+nf, 1n+ne, Con{C.SGot{v, x, key}, acc})

# the output so far
def total(b: C.Cb) -> C.Cb & U32:
  match b:
    case C.Cb{C.Ch{Rr.Rd{z, crc, cnt, +tot, from, at, eof, st}, em, out}, base}:
      (C.Cb{C.Ch{Rr.Rd{z, crc, cnt, tot, from, at, eof, st}, em, out}, base}, tot)

# a batch under way: SPEC or not, its input from byte p to p2, its
# regions decoded, the keys found; and the next one: SPEC or not, to byte
# p3, its regions read
type Bt is Type:
  Bt{spec: Bool, p: U32, p2: U32, xs: List<&1, C.Sx>, fd: Pl.Found, spec2: Bool, p3: U32, t: C.Rt}

# the loop's state: the planner's, what the batch before the one under way
# gave, the output's end
type Lp is Data:
  Lp{st: Pl.PSt, sn: Pl.Seen, tot: U32}

def fuel_of(+cf: Cf) -> Nat:
  Nat.add(8n, Nat.mul(U32.to_nat(65538), U32.to_nat(cf_size(cf))))

# the chain through one batch
def run(xs: List<&1, C.Sx>, c: C.Cb, +fuel: Nat) -> C.Cr:
  C.chain(U32.to_nat(256), fuel, xs, c, lim(), depth())

# the chain through this batch while the next one's regions are decoded
def both(xs: List<&1, C.Sx>, c: C.Cb, +fuel: Nat, t: C.Rt) -> C.Cr & C.St:
  b a = C.specs(t, 16384n, C.E0()) run(xs, c, fuel)
  (a, b)

# a batch's counts
def seen(+spec: Bool, +p: U32, +p2: U32, +o: Nat) -> Pl.Seen:
  Pl.Seen{spec, U32.to_nat((p2 - p : U32)), o, 0n, o}


# the decoder between two steps: the chain, what is left of the batch it
# stopped in, the batch under way, the planner's target
type Pz is Type:
  Pz{c: C.Cb, rest: List<&1, C.Sx>, b: Bt, l: Lp, cf: Cf, t16: Nat}

# a step's bytes, in order, the decoder, and its status: RGo, or the end's
type Nx is Type:
  Nx{out: List<&1, C.Oc>, z: Pz, st: Rr.Rs}

def nx_outs(r: List<&1, C.Oc> & C.Cb, rest: List<&1, C.Sx>, b: Bt, +l: Lp, +cf: Cf, +t16: Nat) -> Nx:
  (xs, c) = r
  Nx{List.reverse(&1, C.Oc, xs), Pz{c, rest, b, l, cf, t16}, Rr.RGo{}}

def nx_tot(r: C.Cb & U32, n: List<&1, C.Sx> & Pl.Found, rest: List<&1, C.Sx>, +cf: Cf, +t16: Nat, +st: Pl.PSt, +spec: Bool, +p: U32, +p2: U32, +tot0: U32, +spec2: Bool, +p3: U32, +spec3: Bool, +p4: U32, t3: C.Rt) -> Nx:
  (c, +tot) = r
  (xs, fd) = n
  nx_outs(outs(c), rest, Bt{spec2, p2, p3, xs, fd, spec3, p4, t3}, Lp{st, seen(spec, p, p2, U32.to_nat((tot - tot0 : U32))), tot}, cf, t16)

def nx_both(r: C.Cr & C.St, +cf: Cf, +t16: Nat, +st: Pl.PSt, +spec: Bool, +p: U32, +p2: U32, +tot0: U32, +spec2: Bool, +p3: U32, +spec3: Bool, +p4: U32, t3: C.Rt) -> Nx:
  (c, t) = r
  match c:
    case C.Cr{c, base, rest, h}:
      nx_tot(total(C.Cb{c, base}), found(C.st_list(t, []), 0n, 0n, []), rest, cf, t16, st, spec, p, p2, tot0, spec2, p3, spec3, p4, t3)

# A batch's reads
# ---------------

# the next batch's reads under way: SPEC or not, a region's bytes, its first
# byte, the regions read (latest first), the next one's first byte and how
# many are left
type Rq is Type:
  Rq{spec: Bool, cs: U32, p3: U32, got: List<&1, C.Rg>, p: U32, left: Nat}

# the decoder while they are: the chain, the batches, the planner's state
type Pw is Type:
  Pw{c: C.Cb, b: Bt, st: Pl.PSt, tot0: U32, cf: Cf, t16: Nat, rq: Rq}

# what one step gives: a step's bytes (Nx), or a read to do
type Sp is Type:
  SOut{n: Nx}
  SIn{w: Pw}

# the region at input byte p: its view's bytes
def vw_n(+size: U32, +look: U32, +cs: U32, +p: U32) -> U32:
  +left = D.pick(U32.is_lt(p, size), (size - p : U32), 0)
  D.pick(U32.is_lt((cs + look : U32), left), (cs + look : U32), left)

# the region at input byte p (a multiple of 4), its view's n bytes in a:
# empty past the input
def region(+spec: Bool, +size: U32, +cs: U32, +p: U32, +n: U32, a: Array<U32>) -> C.Rg:
  +left = D.pick(U32.is_lt(p, size), (size - p : U32), 0)
  +lst = U32.is_le(left, cs)
  +s = D.pick(spec, D.pick(lst, D.pick(U32.is_lt(1024, left), (left - 1024 : U32), 0), cs), 0)
  C.Rg{C.Vw{a, n, p, U32.is_eq(n, left), D.pick(lst, 4294967295, ((p + cs) << 3n : U32))}, 0, (s << 3n : U32)}

# neighbours joined
def rt_pairs(ts: List<&1, C.Rt>) -> List<&1, C.Rt>:
  match ts:
    case Nil{}:
      []
    case Con{a, Nil{}}:
      [a]
    case Con{a, Con{b, t}}:
      Con{C.RNode{a, b}, rt_pairs(t)}

def rt_none() -> C.Rt:
  C.RLeaf{C.Rg{C.Vw{Array.new(U32, 0n, 0), 0, 0, False{}, 0}, 0, 0}}

# the balanced tree of ts in order, once n levels have joined them all (2^n
# at most: more would be lost)
def rt_tree(n: Nat, ts: List<&1, C.Rt>) -> C.Rt:
  match n, ts:
    case k, Nil{}:
      rt_none()
    case 0n, Con{a, t}:
      a
    case 1n+p, Con{a, t}:
      rt_tree(p, rt_pairs(Con{a, t}))

def rt_leaves(gs: List<&1, C.Rg>, acc: List<&1, C.Rt>) -> List<&1, C.Rt>:
  match gs:
    case Nil{}:
      acc
    case Con{g, t}:
      rt_leaves(t, Con{C.RLeaf{g}, acc})

# every view read: the batch before decoded beside the chain
def run_b(b: Bt, c: C.Cb, +st: Pl.PSt, +tot0: U32, +cf: Cf, +t16: Nat, +spec3: Bool, +p4: U32, t3: C.Rt) -> Nx:
  match b:
    case Bt{+spec, +p, +p2, xs, fd, +spec2, +p3, t}:
      nx_both(both(xs, c, fuel_of(cf), t), cf, t16, st, spec, p, p2, tot0, spec2, p3, spec3, p4, t3)

def asked(left: Nat, c: C.Cb, b: Bt, +st: Pl.PSt, +tot0: U32, +cf: Cf, +t16: Nat, +spec: Bool, +cs: U32, +p3: U32, got: List<&1, C.Rg>, +p: U32) -> Sp:
  match left:
    case 0n:
      SOut{run_b(b, c, st, tot0, cf, t16, spec, p, rt_tree(32n, rt_leaves(got, [])))}
    case 1n+l:
      SIn{Pw{c, b, st, tot0, cf, t16, Rq{spec, cs, p3, got, p, l}}}

# a batch's regions: k, at most as many as the input has at cs, ceil(size /
# cs), at least 1; so k cs <= size + cs and a batch's positions never wrap
def nreg(+size: U32, +cs: U32, +k: U32) -> Nat:
  +m = Nat.div(Nat.add(U32.to_nat(size), Nat.sub(U32.to_nat(cs), 1n)), U32.to_nat(cs))
  Pl.clamp(U32.to_nat(k), 1n, Pl.clamp.lo(m, 1n, Nat.is_lt(m, 1n)))

def go(b: Bt, s: Pl.Step, c: C.Cb, +cf: Cf, +t16: Nat, +tot0: U32) -> Sp:
  match b, s:
    case Bt{spec, p, p2, xs, fd, spec2, +p3, t}, Pl.Step{+bt, +st}:
      +cs = cs_of(t16, bt)
      asked(nreg(cf_size(cf), cs, cf_k(cf)), c, Bt{spec, p, p2, xs, fd, spec2, p3, t}, st, tot0, cf, t16, Pl.Batch.spec(bt) && U32.is_lt(p3, cf_size(cf)), cs, p3, [], p3)

# Exported: the read asked: its first byte and how many (0 from byte 0 for a
# region past the input)
def want(w: Pw) -> Pw & U32 & U32:
  match w:
    case Pw{c, b, st, tot0, +cf, t16, Rq{spec, +cs, p3, got, +p, left}}:
      +n = vw_n(cf_size(cf), cf_look(cf), cs, p)
      (Pw{c, b, st, tot0, cf, t16, Rq{spec, cs, p3, got, p, left}}, D.pick(U32.is_eq(n, 0), 0, p), n)

# Exported: the array a read goes into: 512 KiB, zeros past its bytes
def view() -> Array<U32>:
  Array.new(U32, 17n, 0)

# Exported: the read done, its bytes in a
def fed(w: Pw, a: Array<U32>) -> Sp:
  match w:
    case Pw{c, b, st, tot0, +cf, t16, Rq{+spec, +cs, p3, got, +p, left}}:
      asked(left, c, b, st, tot0, cf, t16, spec, cs, p3, Con{region(spec, cf_size(cf), cs, p, vw_n(cf_size(cf), cf_look(cf), cs, p), a), got}, (p + cs : U32))

# the end: the window's last bytes, the reader's status
def nx_end(t: Array<U32> & U32 & Rr.Rd, st: Rr.Rs, xs: List<&1, C.Oc>, +em: U32, b: Bt, +l: Lp, +cf: Cf, +t16: Nat) -> Nx:
  (a, pos, r) = t
  Nx{List.reverse(&1, C.Oc, Con{C.Oc{a, em, (pos - em : U32)}, xs}), Pz{C.start(4n), [], b, l, cf, t16}, st}

def last(c: C.Cb, b: Bt, +l: Lp, +cf: Cf, +t16: Nat) -> Nx:
  match c:
    case C.Cb{C.Ch{rd, +em, xs}, base}:
      match rd:
        case Rr.Rd{z, crc, cnt, total, from, at, eof, st}:
          nx_end(Rr.take(Rr.Rd{z, crc, cnt, total, from, at, eof, Rr.RGo{}}), st, xs, em, b, l, cf, t16)

# one step of the chain alone: what is left of its batch
def add_out(sn: Pl.Seen, +d: Nat) -> Pl.Seen:
  match sn:
    case Pl.NoSeen{}:
      Pl.NoSeen{}
    case Pl.Seen{spec, inb, out, stored, sout}:
      +o = Nat.add(out, d)
      Pl.Seen{spec, inb, o, stored, o}

def more_l(l: Lp, +tot2: U32) -> Lp:
  match l:
    case Lp{st, sn, +tot}:
      Lp{st, add_out(sn, U32.to_nat((tot2 - tot : U32))), tot2}

def more_t(r: C.Cb & U32, rest: List<&1, C.Sx>, b: Bt, l: Lp, +cf: Cf, +t16: Nat) -> Nx:
  (c, tot) = r
  nx_outs(outs(c), rest, b, more_l(l, tot), cf, t16)

def more(r: C.Cr, b: Bt, l: Lp, +cf: Cf, +t16: Nat) -> Nx:
  match r:
    case C.Cr{c, base, rest, h}:
      more_t(total(C.Cb{c, base}), rest, b, l, cf, t16)

def turn(end: Bool, c: C.Cb, b: Bt, l: Lp, +cf: Cf, +t16: Nat) -> Sp:
  match end, b, l:
    case True{}, b, l:
      +ll = l
      SOut{last(c, b, ll, cf, t16)}
    case False{}, Bt{spec, p, p2, xs, +fd, s2, p3, t}, Lp{st, sn, tot}:
      go(Bt{spec, p, p2, xs, fd, s2, p3, t}, Pl.plan(t16, st, sn, fd), c, cf, t16, tot)

def turn0(r: Bt & Bool, c: C.Cb, l: Lp, +cf: Cf, +t16: Nat) -> Sp:
  (b, end) = r
  turn(end, c, b, l, cf, t16)

def bt_end(b: Bt, +size: U32) -> Bt & Bool:
  match b:
    case Bt{spec, +p, p2, xs, fd, s2, p3, t}:
      (Bt{spec, p, p2, xs, fd, s2, p3, t}, U32.is_le(size, p))

# Exported: one step
def next(z: Pz) -> Sp:
  match z:
    case Pz{c, Nil{}, b, l, +cf, t16}:
      turn0(bt_end(b, cf_size(cf)), c, l, cf, t16)
    case Pz{c, Con{x, t}, b, l, +cf, t16}:
      SOut{more(run(Con{x, t}, c, fuel_of(cf)), b, l, cf, t16)}

# Exported: the decoder of an input of m bytes, at its start: k regions a
# batch (0 is 1: a batch of none would not move on)
def start(+m: U32, +tout: U32, +k: U32) -> Pz:
  Pz{C.start(depth()), [], Bt{True{}, 0, 0, [], Pl.NoFound{}, False{}, 0, C.RLeaf{C.Rg{C.Vw{Array.new(U32, 4n, 0), 0, 0, False{}, 0}, 0, 0}}}, Lp{Pl.init(), Pl.NoSeen{}, 0}, Cf{m, 130048, D.pick(U32.is_eq(k, 0), 1, k)}, Nat.mul(U32.to_nat(tout), 16n)}
