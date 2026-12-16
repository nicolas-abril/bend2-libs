# Proved (proof/: lcopy, lsym and lloop); chain.bend, which uses it, is not yet.
# The symbol loop of regions decoded before their window is known:
# deflate/fast.bend's, writing 16-bit lanes, two to a word. A lane is a byte,
# or 256 + an index into the 32 KiB before the region. Same bit buffer, same
# tables, same stops; only the output differs. What lies past the output's
# end is never read, so nothing is wiped on the way out.
import Base
import ../../deflate/deflate.bend as D
import ../../deflate/fast.bend as F

# a lane set, zeros above it in its word
def put(w: Array<U32>, +pos: U32, +v: U32) -> Array<U32>:
  +q = (pos >> 1n : U32)
  F.put_got(Array.get(U32, w, q), q, ((pos .&. 1) << 4n : U32), v)

# len lanes, 8 a turn, from dist back (dist at least 10): the first word
# keeps its low lane when pos is odd
def cp_head(r: Array<U32> & U32, +q: U32, +j: U32, +of: U32, +n: U32) -> F.Cf:
  (w, +old) = r
  +m = U32.shln(1, U32.to_nat((of << 4n : U32)))
  +s = ((j .&. 1) << 4n : U32)
  +jq = (j >> 1n : U32)
  F.cp_tail(F.cp_four(w, q, jq, s, (old .&. (m - 1) : U32), (0 - m : U32)), (n << 1n : U32), q, jq, s, U32.is_gt(n, 7))

# the two lanes from lane s
def two1(r: Array<U32> & U32, +lo: U32, +s: U32) -> Array<U32> & U32:
  (o, hi) = r
  (o, F.fun(lo, hi, s))

def two0(r: Array<U32> & U32, +s: U32) -> Array<U32> & U32:
  (o, +lo) = r
  two1(Array.get(U32, o, ((s >> 1n) + 1 : U32)), lo, ((s .&. 1) << 4n : U32))

def two(o: Array<U32>, +s: U32) -> Array<U32> & U32:
  two0(Array.get(U32, o, (s >> 1n : U32)), s)

def cw_put(r: Array<U32> & U32, +w: U32) -> F.Cf:
  (o, v) = r
  F.Cf{Array.set(U32, o, w, v)}

# a word a turn (the distance at least 2: each word is written before it is
# read)
def cw_loop(n: Nat, c: F.Cf, +w: U32, +s: U32) -> F.Cf:
  match n, c:
    case 0n, r:
      r
    case 1n+p, F.Cf{o}:
      cw_loop(p, cw_put(two(o, s), w), (w + 1 : U32), (s + 2 : U32))

def cw_m1(r: Array<U32> & U32, +v: U32, +w: U32, +odd: U32) -> F.Cf:
  (o, old) = r
  +m = ((0 - odd) .&. 65535 : U32)
  F.Cf{Array.set(U32, o, w, ((old .&. m) .|. (v .&. U32.not(m)) : U32))}

def cw_m0(r: Array<U32> & U32, +w: U32, +odd: U32) -> F.Cf:
  (o, v) = r
  cw_m1(Array.get(U32, o, w), v, w, odd)

def fill(n: Nat, c: F.Cf, +w: U32, +v: U32) -> F.Cf:
  match n, c:
    case 0n, r:
      r
    case 1n+p, F.Cf{o}:
      fill(p, F.Cf{Array.set(U32, o, w, v)}, (w + 1 : U32), v)

def run1(r: Array<U32> & U32, +w: U32, +odd: U32, +k: U32) -> F.Cf:
  (o, v) = r
  +x = (v .&. 65535 : U32)
  +y = (x .|. (x << 16n) : U32)
  fill(U32.to_nat((k - 1 : U32)), cw_m1(Array.get(U32, o, w), y, w, odd), (w + 1 : U32), y)

# distances 1 (a run) and 2 to 9
def near(one: Bool, o: Array<U32>, +pos: U32, +odd: U32, +k: U32, +dist: U32) -> F.Cf:
  match one:
    case True{}:
      run1(two(o, (pos - 1 : U32)), (pos >> 1n : U32), odd, k)
    case False{}:
      cw_loop(U32.to_nat((k - 1 : U32)), cw_m0(two(o, (pos - dist - odd : U32)), (pos >> 1n : U32), odd), ((pos >> 1n) + 1 : U32), (pos - dist - odd + 2 : U32))

def copy(far: Bool, w: Array<U32>, +pos: U32, +len: U32, +dist: U32) -> F.Cf:
  match far:
    case True{}:
      +of = (pos .&. 1 : U32)
      +q = (pos >> 1n : U32)
      cp_head(Array.get(U32, w, q), q, (pos - dist - of : U32), of, (of + len - 1 : U32))
    case False{}:
      near(U32.is_eq(dist, 1), w, pos, (pos .&. 1 : U32), ((len + (pos .&. 1) + 1) >> 1n : U32), dist)

def fz_dist(hit: Bool, a: Array<U32>, +ip: U32, +lo: U32, +hi: U32, +bc: U32, lt: Array<U32>, dt: Array<U32>, out: Array<U32>, +pos: U32, +len: U32, +e: U32) -> F.Fz:
  match hit:
    case True{}:
      +l = (e .&. 15 : U32)
      +x = ((e >> 20n) .&. 15 : U32)
      +t = (l + x : U32)
      +dist = (((e >> 4n) .&. 65535) + (U32.shrn(lo, U32.to_nat(l)) .&. (U32.shln(1, U32.to_nat(x)) - 1)) : U32)
      F.fz_copied(copy(U32.is_ge(dist, 10), out, pos, len, dist), a, ip, F.fun(lo, hi, t), U32.shrn(hi, U32.to_nat(t)), (bc - t : U32), lt, dt, (pos + len : U32))
    case False{}:
      F.Fz{a, ip, lo, hi, bc, lt, dt, out, pos, 3, len}

def fz_dent(r: Array<U32> & U32, a: Array<U32>, +ip: U32, +lo: U32, +hi: U32, +bc: U32, lt: Array<U32>, out: Array<U32>, +pos: U32, +len: U32) -> F.Fz:
  (dt, +e) = r
  fz_dist(U32.is_lt(e, 2147483648), a, ip, lo, hi, bc, lt, dt, out, pos, len, e)

def fz_dref(r: F.Rf, lt: Array<U32>, dt: Array<U32>, out: Array<U32>, +pos: U32, +len: U32) -> F.Fz:
  match r:
    case F.Rf{a, ip, lo, hi, bc}:
      +b = lo
      fz_dent(Array.get(U32, dt, b), a, ip, b, hi, bc, lt, out, pos, len)

def fz_len(hit: Bool, eob: Bool, a: Array<U32>, +ip: U32, +lo: U32, +hi: U32, +bc: U32, lt: Array<U32>, dt: Array<U32>, out: Array<U32>, +pos: U32, +e: U32) -> F.Fz:
  match hit, eob:
    case True{}, False{}:
      +l = (e .&. 15 : U32)
      +x = ((e >> 13n) .&. 7 : U32)
      +t = (l + x : U32)
      +b2 = (bc - t : U32)
      fz_dref(F.refill(a, ip, F.fun(lo, hi, t), U32.shrn(hi, U32.to_nat(t)), b2, U32.is_lt(b2, 32)), lt, dt, out, pos, (((e >> 4n) .&. 511) + (U32.shrn(lo, U32.to_nat(l)) .&. (U32.shln(1, U32.to_nat(x)) - 1)) : U32))
    case True{}, True{}:
      +l = (e .&. 15 : U32)
      F.Fz{a, ip, F.fun(lo, hi, l), U32.shrn(hi, U32.to_nat(l)), (bc - l : U32), lt, dt, out, pos, 1, 0}
    case False{}, k:
      F.Fz{a, ip, lo, hi, bc, lt, dt, out, pos, 2, 0}

# an entry under 4096 is a literal's (its payload is below 256); a miss is
# 2^31, above every other
def fz_sym(lit: Bool, a: Array<U32>, +ip: U32, +lo: U32, +hi: U32, +bc: U32, lt: Array<U32>, dt: Array<U32>, out: Array<U32>, +pos: U32, +e: U32) -> F.Fz:
  match lit:
    case True{}:
      +l = (e .&. 15 : U32)
      F.Fz{a, ip, F.fun(lo, hi, l), U32.shrn(hi, U32.to_nat(l)), (bc - l : U32), lt, dt, put(out, pos, (e >> 4n : U32)), (pos + 1 : U32), 0, 0}
    case False{}:
      fz_len(U32.is_lt(e, 2147483648), U32.is_eq((e >> 4n : U32), 256), a, ip, lo, hi, bc, lt, dt, out, pos, e)

def fz_look(r: Array<U32> & U32, a: Array<U32>, +ip: U32, +lo: U32, +hi: U32, +bc: U32, dt: Array<U32>, out: Array<U32>, +pos: U32) -> F.Fz:
  (lt, +e) = r
  fz_sym(U32.is_lt(e, 4096), a, ip, lo, hi, bc, lt, dt, out, pos, e)

def fz_ref(r: F.Rf, lt: Array<U32>, dt: Array<U32>, out: Array<U32>, +pos: U32) -> F.Fz:
  match r:
    case F.Rf{a, ip, lo, hi, bc}:
      +b = lo
      fz_look(Array.get(U32, lt, b), a, ip, b, hi, bc, dt, out, pos)

def fz_loop(n: Nat, st: F.Fz) -> F.Fe:
  match n, st:
    case 0n, r:
      F.Fe{r, 0n}
    case 1n+p, F.Fz{a, ip, lo, hi, bc, lt, dt, out, pos, stop, len}:
      match stop:
        case 0:
          +c = bc
          fz_loop(p, fz_ref(F.refill(a, ip, lo, hi, c, U32.is_lt(c, 32)), lt, dt, out, pos))
        case s:
          F.Fe{F.Fz{a, ip, lo, hi, bc, lt, dt, out, pos, s, len}, 1n+p}


# In and out
# ----------
# deflate.bend's own step, for a code the tables do not hold

def sl_copied(st: F.Cf, br: D.Br, lit: D.Huf, dst: D.Huf, +cap: U32, +pos: U32, last: Bool) -> D.Cd:
  match st:
    case F.Cf{out}:
      D.Cd{D.Inf{br, out, cap, pos, last}, D.Hs{lit, dst}, False{}}

def dist_fin(r: D.Br & U32, lit: D.Huf, dst: D.Huf, out: Array<U32>, +cap: U32, +pos: U32, +len: U32, +dbase: U32, last: Bool) -> D.Cd:
  (br, extra) = r
  +dist = (dbase + extra : U32)
  sl_copied(copy(U32.is_ge(dist, 10), out, pos, len, dist), br, lit, dst, cap, (pos + len : U32), last)

def dist_sym(d: D.Hd, lit: D.Huf, out: Array<U32>, +cap: U32, +pos: U32, +len: U32, last: Bool) -> D.Cd:
  match d:
    case D.Hd{br, dst, sym}:
      +c = sym
      dist_fin(D.br_bits(U32.to_nat((c >> 16n : U32)), br), lit, dst, out, cap, pos, len, (c .&. 65535 : U32), last)

def len_fin(r: D.Br & U32, lit: D.Huf, dst: D.Huf, out: Array<U32>, +cap: U32, +pos: U32, +lbase: U32, last: Bool) -> D.Cd:
  (br, extra) = r
  dist_sym(D.huf_rdec(br, dst, True{}), lit, out, cap, pos, (lbase + extra : U32), last)

def sym_run(lit_: Bool, eob: Bool, br: D.Br, lit: D.Huf, dst: D.Huf, out: Array<U32>, +cap: U32, +pos: U32, +sym: U32, last: Bool) -> D.Cd:
  match lit_, eob:
    case True{}, k:
      D.Cd{D.Inf{br, put(out, pos, sym), cap, (pos + 1 : U32), last}, D.Hs{lit, dst}, False{}}
    case False{}, True{}:
      D.Cd{D.Inf{br, out, cap, pos, last}, D.Hs{lit, dst}, True{}}
    case False{}, False{}:
      len_fin(D.br_bits(U32.to_nat(((sym >> 9n) .&. 7 : U32)), br), lit, dst, out, cap, pos, (sym .&. 511 : U32), last)

def sym_step(d: D.Hd, dst: D.Huf, out: Array<U32>, +cap: U32, +pos: U32, last: Bool) -> D.Cd:
  match d:
    case D.Hd{br, lit, sym}:
      +v = sym
      sym_run(U32.is_lt(v, 256), U32.is_eq(v, 256), br, lit, dst, out, cap, pos, v, last)

def code_step(st: D.Inf, hs: D.Hs) -> D.Cd:
  match st, hs:
    case D.Inf{br, out, cap, pos, last}, D.Hs{lit, dst}:
      sym_step(D.huf_rdec(br, lit, False{}), dst, out, cap, pos, last)

def fl_stop(stop: U32, br: D.Br, lc: Array<U32>, ls: Array<U32>, lt: Array<U32>, dc: Array<U32>, ds: Array<U32>, dt: Array<U32>, out: Array<U32>, +cap: U32, +pos: U32, +len: U32, last: Bool, left: Nat) -> F.Fl:
  match stop:
    case 0:
      F.Fl{D.Cd{D.Inf{br, out, cap, pos, last}, D.Hs{D.Huf{lc, ls, lt}, D.Huf{dc, ds, dt}}, False{}}, 0n}
    case 1:
      F.Fl{D.Cd{D.Inf{br, out, cap, pos, last}, D.Hs{D.Huf{lc, ls, lt}, D.Huf{dc, ds, dt}}, True{}}, 0n}
    case 2:
      F.Fl{code_step(D.Inf{br, out, cap, pos, last}, D.Hs{D.Huf{lc, ls, lt}, D.Huf{dc, ds, dt}}), left}
    case k:
      F.Fl{dist_sym(D.huf_rdec(br, D.Huf{dc, ds, dt}, True{}), D.Huf{lc, ls, lt}, out, cap, pos, len, last), left}

# the bytes in the buffer past its first 31 bits go back to the reader
# (the loop took them from the input; those before may be older)
def fl_out(r: F.Fe, lc: Array<U32>, ls: Array<U32>, dc: Array<U32>, ds: Array<U32>, +n: U32, +cap: U32, last: Bool) -> F.Fl:
  match r:
    case F.Fe{st, left}:
      match st:
        case F.Fz{a, ip, lo, hi, bc, lt, dt, out, pos, stop, len}:
          +c = bc
          +at = pos
          +k = D.pick(U32.is_lt(c, 32), 0, ((c - 24) >> 3n : U32))
          +r = (c - (k << 3n) : U32)
          fl_stop(stop, D.Br{a, ((ip << 2n) - k : U32), n, (lo .&. (U32.shln(1, U32.to_nat(r)) - 1) : U32), r}, lc, ls, lt, dc, ds, dt, out, cap, at, len, last, left)

# the reader's buffer with the rest of the input word its byte is in
def fl_in(r: Array<U32> & U32, left: Nat, +ip: U32, +n: U32, +buf: U32, +cnt: U32, hs: D.Hs, out: Array<U32>, +cap: U32, +pos: U32, last: Bool) -> F.Fl:
  match r, hs:
    case (a, w), D.Hs{lit, dst}:
      match lit, dst:
        case D.Huf{lc, ls, lt}, D.Huf{dc, ds, dt}:
          +s = ((ip .&. 3) << 3n : U32)
          +v = U32.shrn(w, U32.to_nat(s))
          fl_out(fz_loop(left, F.Fz{a, ((ip >> 2n) + 1 : U32), (buf .|. U32.shln(v, U32.to_nat(cnt)) : U32), U32.shrn((v >> 1n : U32), U32.to_nat((31 - cnt : U32))), (cnt + 32 - s : U32), lt, dt, out, pos, 0, 0}), lc, ls, dc, ds, n, cap, last)

def fl_try(few: Bool, left: Nat, a: Array<U32>, +bp: U32, +n: U32, +buf: U32, +cnt: U32, hs: D.Hs, out: Array<U32>, +cap: U32, +pos: U32, last: Bool) -> F.Fl:
  match few:
    case True{}:
      fl_in(Array.get(U32, a, (bp >> 2n : U32)), left, bp, n, buf, cnt, hs, out, cap, pos, last)
    case False{}:
      F.Fl{code_step(D.Inf{D.Br{a, bp, n, buf, cnt}, out, cap, pos, last}, hs), F.pred(left)}

def fl_inf(left: Nat, st: D.Inf, hs: D.Hs) -> F.Fl:
  match st:
    case D.Inf{br, out, cap, pos, last}:
      match br:
        case D.Br{a, bp, n, buf, cnt}:
          +c = cnt
          fl_try(U32.is_lt(c, 32), left, a, bp, n, buf, c, hs, out, cap, pos, last)

def fl_run(cd: D.Cd, left: Nat) -> F.Fl:
  match cd:
    case D.Cd{inf, hs, done}:
      match done:
        case True{}:
          F.Fl{D.Cd{inf, hs, True{}}, 0n}
        case False{}:
          fl_inf(left, inf, hs)

def fl_loop(fuel: Nat, st: F.Fl) -> D.Cd:
  match fuel, st:
    case 0n, F.Fl{cd, left}:
      cd
    case 1n+p, F.Fl{cd, left}:
      match left:
        case 0n:
          cd
        case 1n+q:
          fl_loop(p, fl_run(cd, 1n+q))

# k symbols of a Huffman block, as D.codes
def codes(+k: U32, br: D.Br, out: Array<U32>, +pos: U32, hs: D.Hs, last: Bool) -> D.Cd:
  fl_loop(1n+U32.to_nat(k), F.Fl{D.Cd{D.Inf{br, out, k, pos, last}, hs, False{}}, U32.to_nat(k)})
