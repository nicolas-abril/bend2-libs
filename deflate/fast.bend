# gralha-deflate's fast Huffman loop: what deflate.bend's codes does, over a
# 64-bit bit buffer (two words) that takes the input a whole aligned word at
# a time, with copies written as whole words. A copy leaves up to 15 bytes
# of garbage past the output's end; codes clears them before it returns.
#
# lo is the next 32 bits of the stream, hi the ones after, bc how many of
# the 64 are read (zeros above); ip the next input word. A symbol starts
# with 32 bits or more, which hold a literal/length code with its extra
# bits (20); so does its distance (28).
import Base
import ../byte-words/words.bend as Words
import ./deflate.bend as D

# Bits
# ----

# the low word of hi:lo >> s, for s below 32 (the compiler makes the
# spelling one 64-bit shift)
def fun(+lo: U32, +hi: U32, +s: U32) -> U32:
  (U32.shrn(lo, U32.to_nat(s)) .|. U32.shln((hi << 1n : U32), U32.to_nat((31 - s : U32))) : U32)

# the bits with a word more when fewer than 32 wait
type Rf is Type:
  Rf{a: Array<U32>, ip: U32, lo: U32, hi: U32, bc: U32}

def rf_got(r: Array<U32> & U32, +ip: U32, +lo: U32, +bc: U32) -> Rf:
  (a, +w) = r
  Rf{a, (ip + 1 : U32), (lo .|. U32.shln(w, U32.to_nat(bc)) : U32), U32.shrn((w >> 1n : U32), U32.to_nat((31 - bc : U32))), (bc + 32 : U32)}

def refill(a: Array<U32>, +ip: U32, +lo: U32, +hi: U32, +bc: U32, short: Bool) -> Rf:
  match short:
    case True{}:
      rf_got(Array.get(U32, a, ip), ip, lo, bc)
    case False{}:
      Rf{a, ip, lo, hi, bc}

# Copies
# ------

# four words from word q on, the bytes from word j's byte s / 8 on; the
# first word keeps its bytes under keep's mask
def cp_set(r: Array<U32> & U32, +q: U32, +s: U32, +old: U32, +mask: U32, +s0: U32, +s1: U32, +s2: U32, +s3: U32) -> Array<U32>:
  (w, +s4) = r
  +d0 = (old .|. (fun(s0, s1, s) .&. mask) : U32)
  +d1 = fun(s1, s2, s)
  +d2 = fun(s2, s3, s)
  +d3 = fun(s3, s4, s)
  Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, w, q, d0), (q + 1 : U32), d1), (q + 2 : U32), d2), (q + 3 : U32), d3)

def cp_s3(r: Array<U32> & U32, +q: U32, +j: U32, +s: U32, +old: U32, +mask: U32, +s0: U32, +s1: U32, +s2: U32) -> Array<U32>:
  (w, +s3) = r
  cp_set(Array.get(U32, w, (j + 4 : U32)), q, s, old, mask, s0, s1, s2, s3)

def cp_s2(r: Array<U32> & U32, +q: U32, +j: U32, +s: U32, +old: U32, +mask: U32, +s0: U32, +s1: U32) -> Array<U32>:
  (w, +s2) = r
  cp_s3(Array.get(U32, w, (j + 3 : U32)), q, j, s, old, mask, s0, s1, s2)

def cp_s1(r: Array<U32> & U32, +q: U32, +j: U32, +s: U32, +old: U32, +mask: U32, +s0: U32) -> Array<U32>:
  (w, +s1) = r
  cp_s2(Array.get(U32, w, (j + 2 : U32)), q, j, s, old, mask, s0, s1)

def cp_s0(r: Array<U32> & U32, +q: U32, +j: U32, +s: U32, +old: U32, +mask: U32) -> Array<U32>:
  (w, +s0) = r
  cp_s1(Array.get(U32, w, (j + 1 : U32)), q, j, s, old, mask, s0)

def cp_four(w: Array<U32>, +q: U32, +j: U32, +s: U32, +old: U32, +mask: U32) -> Array<U32>:
  cp_s0(Array.get(U32, w, j), q, j, s, old, mask)

type Cf is Type:
  Cf{w: Array<U32>}

# 16 bytes a turn, from the second on
def cp_more(n: Nat, st: Cf, +q: U32, +j: U32, +s: U32) -> Cf:
  match n, st:
    case 0n, r:
      r
    case 1n+p, Cf{w}:
      cp_more(p, Cf{cp_four(w, q, j, s, 0, 4294967295)}, (q + 4 : U32), (j + 4 : U32), s)

def cp_tail(w: Array<U32>, +n: U32, +q: U32, +j: U32, +s: U32, more: Bool) -> Cf:
  match more:
    case False{}:
      Cf{w}
    case True{}:
      cp_more(U32.to_nat((n >> 4n : U32)), Cf{w}, (q + 4 : U32), (j + 4 : U32), s)

def cp_head(r: Array<U32> & U32, +q: U32, +j: U32, +of: U32, +n: U32) -> Cf:
  (w, +old) = r
  +m = U32.shln(1, U32.to_nat((of << 3n : U32)))
  +s = ((j .&. 3) << 3n : U32)
  +jq = (j >> 2n : U32)
  cp_tail(cp_four(w, q, jq, s, (old .&. (m - 1) : U32), (0 - m : U32)), n, q, jq, s, U32.is_gt(n, 15))

# a byte set, zeros above it in its word
def put_got(r: Array<U32> & U32, +q: U32, +s: U32, +b: U32) -> Array<U32>:
  (w, +old) = r
  Array.set(U32, w, q, ((old .&. (U32.shln(1, U32.to_nat(s)) - 1)) .|. U32.shln(b, U32.to_nat(s)) : U32))

def put(w: Array<U32>, +pos: U32, +b: U32) -> Array<U32>:
  +q = (pos >> 2n : U32)
  put_got(Array.get(U32, w, q), q, ((pos .&. 3) << 3n : U32), b)

def cb_put(r: Array<U32> & U32, +pos: U32) -> Cf:
  (w, +b) = r
  Cf{put(w, pos, b)}

def cp_bytes(n: Nat, st: Cf, +pos: U32, +dist: U32) -> Cf:
  match n, st:
    case 0n, r:
      r
    case 1n+p, Cf{w}:
      cp_bytes(p, cb_put(Words.byte_at(w, (pos - dist : U32)), pos), (pos + 1 : U32), dist)

# len bytes from dist back: whole words when the source is 20 bytes or
# more behind (a turn then reads only words already written) and starts in
# the window also when moved back to pos's word, else a byte at a time
def copy(far: Bool, w: Array<U32>, +pos: U32, +len: U32, +dist: U32) -> Cf:
  match far:
    case True{}:
      +of = (pos .&. 3 : U32)
      +q = (pos >> 2n : U32)
      cp_head(Array.get(U32, w, q), q, (pos - dist - of : U32), of, (of + len - 1 : U32))
    case False{}:
      cp_bytes(U32.to_nat(len), Cf{w}, pos, dist)

# Symbols
# -------
# the loop takes what the fast tables hold: a code they do not (longer than
# their root, or none) stops it, for deflate.bend's own step to take

# stop: 0 go on, 1 the block's end, 2 a literal/length code and 3 a
# distance code (of a match of len bytes) the table does not hold
type Fz is Type:
  Fz{a: Array<U32>, ip: U32, lo: U32, hi: U32, bc: U32, lt: Array<U32>, dt: Array<U32>, out: Array<U32>, pos: U32, stop: U32, len: U32}

type Fe is Type:
  Fe{st: Fz, left: Nat}

def fz_copied(st: Cf, a: Array<U32>, +ip: U32, +lo: U32, +hi: U32, +bc: U32, lt: Array<U32>, dt: Array<U32>, +pos: U32) -> Fz:
  match st:
    case Cf{out}:
      Fz{a, ip, lo, hi, bc, lt, dt, out, pos, 0, 0}

def fz_dist(hit: Bool, a: Array<U32>, +ip: U32, +lo: U32, +hi: U32, +bc: U32, lt: Array<U32>, dt: Array<U32>, out: Array<U32>, +pos: U32, +len: U32, +e: U32, +dist: U32) -> Fz:
  match hit:
    case True{}:
      +l = (e .&. 15 : U32)
      +x = ((e >> 20n) .&. 15 : U32)
      +t = (l + x : U32)
      fz_copied(copy(U32.is_ge(dist, 20) && U32.is_le((dist + 3 : U32), pos), out, pos, len, dist), a, ip, fun(lo, hi, t), U32.shrn(hi, U32.to_nat(t)), (bc - t : U32), lt, dt, (pos + len : U32))
    case False{}:
      Fz{a, ip, lo, hi, bc, lt, dt, out, pos, 3, len}

def fz_dent(r: Array<U32> & U32, a: Array<U32>, +ip: U32, +lo: U32, +hi: U32, +bc: U32, lt: Array<U32>, out: Array<U32>, +pos: U32, +len: U32, +mb: U32) -> Fz:
  (dt, +e) = r
  +l = (e .&. 15 : U32)
  +x = ((e >> 20n) .&. 15 : U32)
  +dist = (((e >> 4n) .&. 65535) + (U32.shrn(lo, U32.to_nat(l)) .&. (U32.shln(1, U32.to_nat(x)) - 1)) : U32)
  fz_dist(U32.is_lt(e, 16777216) && U32.is_le((dist + mb : U32), pos), a, ip, lo, hi, bc, lt, dt, out, pos, len, e, dist)

def fz_dref(r: Rf, lt: Array<U32>, dt: Array<U32>, out: Array<U32>, +pos: U32, +len: U32, +mb: U32) -> Fz:
  match r:
    case Rf{a, ip, lo, hi, bc}:
      +b = lo
      fz_dent(Array.get(U32, dt, b), a, ip, b, hi, bc, lt, out, pos, len, mb)

def fz_len(hit: Bool, eob: Bool, a: Array<U32>, +ip: U32, +lo: U32, +hi: U32, +bc: U32, lt: Array<U32>, dt: Array<U32>, out: Array<U32>, +pos: U32, +e: U32, +mb: U32) -> Fz:
  match hit, eob:
    case True{}, False{}:
      +l = (e .&. 15 : U32)
      +x = ((e >> 13n) .&. 7 : U32)
      +t = (l + x : U32)
      +b2 = (bc - t : U32)
      fz_dref(refill(a, ip, fun(lo, hi, t), U32.shrn(hi, U32.to_nat(t)), b2, U32.is_lt(b2, 32)), lt, dt, out, pos, (((e >> 4n) .&. 511) + (U32.shrn(lo, U32.to_nat(l)) .&. (U32.shln(1, U32.to_nat(x)) - 1)) : U32), mb)
    case True{}, True{}:
      +l = (e .&. 15 : U32)
      Fz{a, ip, fun(lo, hi, l), U32.shrn(hi, U32.to_nat(l)), (bc - l : U32), lt, dt, out, pos, 1, 0}
    case False{}, k:
      Fz{a, ip, lo, hi, bc, lt, dt, out, pos, 2, 0}

# an entry under 4096 is a literal's (its payload is below 256); a miss is
# 2^31, above every other
def fz_sym(lit: Bool, a: Array<U32>, +ip: U32, +lo: U32, +hi: U32, +bc: U32, lt: Array<U32>, dt: Array<U32>, out: Array<U32>, +pos: U32, +e: U32, +mb: U32) -> Fz:
  match lit:
    case True{}:
      +l = (e .&. 15 : U32)
      Fz{a, ip, fun(lo, hi, l), U32.shrn(hi, U32.to_nat(l)), (bc - l : U32), lt, dt, put(out, pos, (e >> 4n : U32)), (pos + 1 : U32), 0, 0}
    case False{}:
      fz_len(U32.is_lt(e, 131072), U32.is_eq((e >> 4n : U32), 256), a, ip, lo, hi, bc, lt, dt, out, pos, e, mb)

def fz_look(r: Array<U32> & U32, a: Array<U32>, +ip: U32, +lo: U32, +hi: U32, +bc: U32, dt: Array<U32>, out: Array<U32>, +pos: U32, +mb: U32) -> Fz:
  (lt, +e) = r
  fz_sym(U32.is_lt(e, 4096), a, ip, lo, hi, bc, lt, dt, out, pos, e, mb)

def fz_ref(r: Rf, lt: Array<U32>, dt: Array<U32>, out: Array<U32>, +pos: U32, +mb: U32) -> Fz:
  match r:
    case Rf{a, ip, lo, hi, bc}:
      +b = lo
      fz_look(Array.get(U32, lt, b), a, ip, b, hi, bc, dt, out, pos, mb)

def fz_loop(n: Nat, st: Fz, +mb: U32) -> Fe:
  match n, st:
    case 0n, r:
      Fe{r, 0n}
    case 1n+p, Fz{a, ip, lo, hi, bc, lt, dt, out, pos, stop, len}:
      match stop:
        case 0:
          +c = bc
          fz_loop(p, fz_ref(refill(a, ip, lo, hi, c, U32.is_lt(c, 32)), lt, dt, out, pos, mb), mb)
        case s:
          Fe{Fz{a, ip, lo, hi, bc, lt, dt, out, pos, s, len}, 1n+p}

# In and out
# ----------

# the bytes from pos on zeroed: a copy writes at most 15 past its end
def wipe_got(r: Array<U32> & U32, +q: U32, +s: U32, +e: U32) -> Array<U32>:
  (w, +old) = r
  +d = (old .&. (U32.shln(1, U32.to_nat(s)) - 1) : U32)
  Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, w, q, d), (q + 1 : U32), 0), (q + 2 : U32), 0), (q + 3 : U32), 0), e, 0)

def wipe(w: Array<U32>, +pos: U32) -> Array<U32>:
  +q = (pos >> 2n : U32)
  wipe_got(Array.get(U32, w, q), q, ((pos .&. 3) << 3n : U32), ((pos + 14) >> 2n : U32))

# a decoder between two runs of the loop, and the symbols left to decode
type Fl is Type:
  Fl{cd: D.Cd, left: Nat}

def pred(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      p

def fl_stop(stop: U32, br: D.Br, lc: Array<U32>, ls: Array<U32>, lt: Array<U32>, dc: Array<U32>, ds: Array<U32>, dt: Array<U32>, out: Array<U32>, +cap: U32, +pos: U32, +len: U32, last: Bool, left: Nat, +mb: U32) -> Fl:
  match stop:
    case 0:
      Fl{D.Cd{D.Inf{br, out, cap, pos, last}, D.Hs{D.Huf{lc, ls, lt}, D.Huf{dc, ds, dt}}, False{}}, 0n}
    case 1:
      Fl{D.Cd{D.Inf{br, out, cap, pos, last}, D.Hs{D.Huf{lc, ls, lt}, D.Huf{dc, ds, dt}}, True{}}, 0n}
    case 2:
      Fl{D.code_stepc(D.Inf{br, out, cap, pos, last}, D.Hs{D.Huf{lc, ls, lt}, D.Huf{dc, ds, dt}}, mb), left}
    case k:
      Fl{D.dist_symc(D.huf_rdec(br, D.Huf{dc, ds, dt}, True{}), D.Huf{lc, ls, lt}, out, cap, pos, len, last, mb), left}

# the bytes in the buffer past its first 31 bits go back to the reader
# (the loop took them from the input; those before may be older)
def fl_out(r: Fe, lc: Array<U32>, ls: Array<U32>, dc: Array<U32>, ds: Array<U32>, +n: U32, +cap: U32, last: Bool, +mb: U32) -> Fl:
  match r:
    case Fe{st, left}:
      match st:
        case Fz{a, ip, lo, hi, bc, lt, dt, out, pos, stop, len}:
          +c = bc
          +at = pos
          +k = D.pick(U32.is_lt(c, 32), 0, ((c - 24) >> 3n : U32))
          +r = (c - (k << 3n) : U32)
          fl_stop(stop, D.Br{a, ((ip << 2n) - k : U32), n, (lo .&. (U32.shln(1, U32.to_nat(r)) - 1) : U32), r}, lc, ls, lt, dc, ds, dt, wipe(out, at), cap, at, len, last, left, mb)

# the reader's buffer with the rest of the input word its byte is in
def fl_in(r: Array<U32> & U32, left: Nat, +ip: U32, +n: U32, +buf: U32, +cnt: U32, hs: D.Hs, out: Array<U32>, +cap: U32, +pos: U32, last: Bool, +mb: U32) -> Fl:
  match r, hs:
    case (a, w), D.Hs{lit, dst}:
      match lit, dst:
        case D.Huf{lc, ls, lt}, D.Huf{dc, ds, dt}:
          +s = ((ip .&. 3) << 3n : U32)
          +v = U32.shrn(w, U32.to_nat(s))
          fl_out(fz_loop(left, Fz{a, ((ip >> 2n) + 1 : U32), (buf .|. U32.shln(v, U32.to_nat(cnt)) : U32), U32.shrn((v >> 1n : U32), U32.to_nat((31 - cnt : U32))), (cnt + 32 - s : U32), lt, dt, out, pos, 0, 0}, mb), lc, ls, dc, ds, n, cap, last, mb)

def fl_try(few: Bool, left: Nat, a: Array<U32>, +bp: U32, +n: U32, +buf: U32, +cnt: U32, hs: D.Hs, out: Array<U32>, +cap: U32, +pos: U32, last: Bool, +mb: U32) -> Fl:
  match few:
    case True{}:
      fl_in(Array.get(U32, a, (bp >> 2n : U32)), left, bp, n, buf, cnt, hs, out, cap, pos, last, mb)
    case False{}:
      Fl{D.code_stepc(D.Inf{D.Br{a, bp, n, buf, cnt}, out, cap, pos, last}, hs, mb), pred(left)}

def fl_inf(left: Nat, st: D.Inf, hs: D.Hs, +mb: U32) -> Fl:
  match st:
    case D.Inf{br, out, cap, pos, last}:
      match br:
        case D.Br{a, bp, n, buf, cnt}:
          +c = cnt
          fl_try(U32.is_lt(c, 32), left, a, bp, n, buf, c, hs, out, cap, pos, last, mb)

def fl_run(cd: D.Cd, left: Nat, +mb: U32) -> Fl:
  match cd:
    case D.Cd{inf, hs, done}:
      match done:
        case True{}:
          Fl{D.Cd{inf, hs, True{}}, 0n}
        case False{}:
          fl_inf(left, inf, hs, mb)

def fl_loop(fuel: Nat, st: Fl, +mb: U32) -> D.Cd:
  match fuel, st:
    case 0n, Fl{cd, left}:
      cd
    case 1n+p, Fl{cd, left}:
      match left:
        case 0n:
          cd
        case 1n+q:
          fl_loop(p, fl_run(cd, 1n+q, mb), mb)

# k symbols of a Huffman block, as D.codes
def codes(+k: U32, br: D.Br, out: Array<U32>, +pos: U32, hs: D.Hs, last: Bool, +mb: U32) -> D.Cd:
  fl_loop(1n+U32.to_nat(k), Fl{D.Cd{D.Inf{br, out, k, pos, last}, hs, False{}}, U32.to_nat(k)}, mb)
