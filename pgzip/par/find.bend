# NOT PROVED YET (PAR-PLAN.md lists what is): nothing outside pgzip may use it.
# The finder (PAR-PLAN.md 1.3): the first bit of a region where a dynamic
# block may start. A guess only: the chain re-verifies every key it uses,
# so nothing is proved of it. Candidates come 32 bit offsets at a time
# (one word's mask: BFINAL 0, BTYPE 10, HLIT and HDIST below 30), then the
# code length code must be complete, then both of the block's codes.
import Base
import ../../byte-words/words.bend as Words
import ../../deflate/deflate.bend as D
import ../../gzip-frame/head.bend as Gzh

# no key
def none() -> U32:
  4294967295

type Fd is Type:
  Fd{a: Array<U32>, key: U32}

# 32 bits from bit q
def b32_hi(r: Array<U32> & U32, +lo: U32, +j: U32) -> Array<U32> & U32:
  (a, hi) = r
  (a, (U32.shrn(lo, U32.to_nat(j)) .|. U32.shln((hi << 1n : U32), U32.to_nat((31 - j : U32))) : U32))

def b32_lo(r: Array<U32> & U32, +q: U32) -> Array<U32> & U32:
  (a, lo) = r
  b32_hi(Array.get(U32, a, ((q >> 5n) + 1 : U32)), lo, (q .&. 31 : U32))

def bits32(a: Array<U32>, +q: U32) -> Array<U32> & U32:
  b32_lo(Array.get(U32, a, (q >> 5n : U32)), q)

# The code length code's Kraft sum (of 128), four 3-bit lengths at a time
# through a table of their sums (2^12 words)
def kr_one(+l: U32) -> U32:
  D.pick(U32.is_eq(l, 0), 0, U32.shrn(128, U32.to_nat(l)))

def kr_four(+w: U32) -> U32:
  ((kr_one((w .&. 7 : U32)) + kr_one(((w >> 3n) .&. 7 : U32)) : U32) + (kr_one(((w >> 6n) .&. 7 : U32)) + kr_one(((w >> 9n) .&. 7 : U32)) : U32) : U32)

def kr_fill(n: Nat, t: Array<U32>, +i: U32) -> Array<U32>:
  match n:
    case 0n:
      t
    case 1n+p:
      kr_fill(p, Array.set(U32, t, i, kr_four(i)), (i + 1 : U32))

def kr_tab() -> Array<U32>:
  kr_fill(U32.to_nat(4096), Array.new(U32, 12n, 0), 0)

# the region's words and the table
type Pr is Type:
  Pr{a: Array<U32>, t: Array<U32>, ok: Bool}

def kr_add(r: Array<U32> & U32, +s: U32) -> Array<U32> & U32:
  (t, x) = r
  (t, (s + x : U32))

def kr_at(r: Array<U32> & U32, +w: U32) -> Array<U32> & U32:
  (t, s) = r
  kr_add(Array.get(U32, t, (w .&. 4095 : U32)), s)

def pr_of(r: Array<U32> & U32, a: Array<U32>) -> Pr:
  (t, s) = r
  Pr{a, t, U32.is_eq(s, 128)}

# the low 3 k bits of w
def low3(+w: U32, +k: U32) -> U32:
  (w .&. (U32.shln(1, U32.to_nat(((k << 1n) + k : U32))) - 1 : U32) : U32)

def pre_go(r: Array<U32> & U32, t: Array<U32>, +k: U32, +w: U32) -> Pr:
  (a, y) = r
  +k1 = D.pick(U32.is_lt(10, k), 10, k)
  +w1 = low3(w, k1)
  +w2 = low3(y, (k - k1 : U32))
  pr_of(kr_at(kr_at(kr_at(kr_at(kr_at(kr_at((t, 0), w1), (w1 >> 12n : U32)), (w1 >> 24n : U32)), w2), (w2 >> 12n : U32)), (w2 >> 24n : U32)), a)

def pre_w(r: Array<U32> & U32, t: Array<U32>, +q: U32, +k: U32) -> Pr:
  (a, +w) = r
  pre_go(bits32(a, (q + 47 : U32)), t, k, w)

def pre_k(r: Array<U32> & U32, t: Array<U32>, +q: U32) -> Pr:
  (a, +v) = r
  pre_w(bits32(a, (q + 17 : U32)), t, q, (((v >> 13n) .&. 15) + 4 : U32))

# whether the code length code of the header at bit q is complete
def pre_ok(a: Array<U32>, t: Array<U32>, +q: U32) -> Pr:
  pre_k(bits32(a, q), t, q)

# The block's two codes
# ---------------------

# the Kraft sum (of 32768) of n lengths from word i, and how many are not 0
type Ks is Type:
  Ks{lens: Array<U32>, sum: U32, some: U32}

def ks_add(r: Array<U32> & U32, +sum: U32, +some: U32) -> Ks:
  (lens, l) = r
  +x = l
  Ks{lens, (sum + D.pick(U32.is_eq(x, 0), 0, U32.shrn(32768, U32.to_nat(x))) : U32), (some + D.pick(U32.is_eq(x, 0), 0, 1) : U32)}

def ks_loop(n: Nat, st: Ks, +i: U32) -> Ks:
  match n, st:
    case 0n, r:
      r
    case 1n+p, Ks{lens, sum, some}:
      ks_loop(p, ks_add(Array.get(U32, lens, i), sum, some), (i + 1 : U32))

def br_arr(br: D.Br) -> Array<U32>:
  match br:
    case D.Br{a, pos, n, buf, cnt}:
      a

def ct_end(r: Array<U32> & U32, br: D.Br, +lit: Bool, +dst: Bool) -> Array<U32> & Bool:
  (lens, eob) = r
  (br_arr(br), lit && dst && U32.is_ne(eob, 0))

def ct_dst(s: Ks, br: D.Br, +lit: Bool) -> Array<U32> & Bool:
  match s:
    case Ks{lens, sum, some}:
      ct_end(Array.get(U32, lens, 256), br, lit, U32.is_eq(sum, 32768) || U32.is_lt(some, 2))

def ct_lit(s: Ks, br: D.Br, +nlit: U32, +ndist: U32) -> Array<U32> & Bool:
  match s:
    case Ks{lens, sum, some}:
      ct_dst(ks_loop(U32.to_nat(ndist), Ks{lens, 0, 0}, nlit), br, U32.is_eq(sum, 32768))

def ct_lens(dy: D.Dl, +nlit: U32, +ndist: U32) -> Array<U32> & Bool:
  match dy:
    case D.Dl{y, h, more}:
      match y:
        case D.Dy{br, lens, i, n, prev}:
          ct_lit(ks_loop(U32.to_nat(nlit), Ks{lens, 0, 0}, 0), br, nlit, ndist)

def ct_body(cl: D.Dy, +nlit: U32, +ndist: U32) -> Array<U32> & Bool:
  match cl:
    case D.Dy{br, cl_lens, i, k, prev}:
      +total = (nlit + ndist : U32)
      ct_lens(D.rl_loop(U32.to_nat((total + 1 : U32)), D.Dl{D.Dy{br, Array.new(U32, 9n, 0), 0, total, 0}, D.huf_build(cl_lens, 19, D.KP{}), True{}}), nlit, ndist)

def ct_hclen(r: D.Br & U32, +nlit: U32, +ndist: U32) -> Array<U32> & Bool:
  (br, hclen) = r
  ct_body(D.cl_lens(U32.to_nat((hclen + 4 : U32)), D.Dy{br, Array.new(U32, 5n, 0), 0, 0, 0}), nlit, ndist)

def ct_hdist(r: D.Br & U32, +nlit: U32) -> Array<U32> & Bool:
  (br, hdist) = r
  ct_hclen(D.br_bits(4n, br), nlit, (hdist + 1 : U32))

def ct_hlit(r: D.Br & U32) -> Array<U32> & Bool:
  (br, hlit) = r
  ct_hdist(D.br_bits(5n, br), (hlit + 257 : U32))

def ct_hd(r: D.Br & U32) -> Array<U32> & Bool:
  (br, hd) = r
  ct_hlit(D.br_bits(5n, br))

def ct_at(r: Array<U32> & U32, +q: U32, +n: U32) -> Array<U32> & Bool:
  (a, x) = r
  +j = (q .&. 7 : U32)
  ct_hd(D.br_bits(3n, D.Br{a, ((q >> 3n) + 1 : U32), n, U32.shrn(x, U32.to_nat(j)), (8 - j : U32)}))

# whether the dynamic header at bit q gives complete codes
def codes_ok(a: Array<U32>, +q: U32, +n: U32) -> Array<U32> & Bool:
  ct_at(Words.byte_at(a, (q >> 3n : U32)), q, n)

# The scan
# --------

# 32 offsets from word i: their candidates
def mask(+v: U32, +w: U32) -> U32:
  +b1 = ((v >> 1n) .|. (w << 31n) : U32)
  +b2 = ((v >> 2n) .|. (w << 30n) : U32)
  +b4 = ((v >> 4n) .|. (w << 28n) : U32)
  +b5 = ((v >> 5n) .|. (w << 27n) : U32)
  +b6 = ((v >> 6n) .|. (w << 26n) : U32)
  +b7 = ((v >> 7n) .|. (w << 25n) : U32)
  +b9 = ((v >> 9n) .|. (w << 23n) : U32)
  +ba = ((v >> 10n) .|. (w << 22n) : U32)
  +bb = ((v >> 11n) .|. (w << 21n) : U32)
  +bc = ((v >> 12n) .|. (w << 20n) : U32)
  +z01 = ((v .|. b1) .^. 4294967295 : U32)
  +h = ((b4 .&. b5) .&. (b6 .&. b7) : U32)
  +d = ((b9 .&. ba) .&. (bb .&. bc) : U32)
  ((z01 .&. b2) .&. ((h .|. d) .^. 4294967295) : U32)

# the scan: at bit q (its word's mask m shifted down to q), to bit end;
# key is the answer once found or done
type Sc is Type:
  Sc{a: Array<U32>, t: Array<U32>, q: U32, m: U32, key: U32, done: Bool}

def sc_full(r: Array<U32> & Bool, t: Array<U32>, +q: U32, +m: U32) -> Sc:
  (a, ok) = r
  match ok:
    case True{}:
      Sc{a, t, q, m, q, True{}}
    case False{}:
      Sc{a, t, (q + 1 : U32), (m >> 1n : U32), none(), False{}}

def sc_ok(ok: Bool, a: Array<U32>, t: Array<U32>, +q: U32, +m: U32, +n: U32) -> Sc:
  match ok:
    case True{}:
      sc_full(codes_ok(a, q, n), t, q, m)
    case False{}:
      Sc{a, t, (q + 1 : U32), (m >> 1n : U32), none(), False{}}

def sc_pre(r: Pr, +q: U32, +m: U32, +n: U32) -> Sc:
  match r:
    case Pr{a, t, ok}:
      sc_ok(ok, a, t, q, m, n)

def sc_w2(r: Array<U32> & U32, t: Array<U32>, +q: U32, +v: U32) -> Sc:
  (a, w) = r
  +m = mask(v, w)
  Sc{a, t, D.pick(U32.is_eq(m, 0), (q + 32 : U32), q), m, none(), False{}}

def sc_w1(r: Array<U32> & U32, t: Array<U32>, +q: U32) -> Sc:
  (a, v) = r
  sc_w2(Array.get(U32, a, ((q >> 5n) + 1 : U32)), t, q, v)

# the next word (q past it when it has no candidate)
def sc_word(end: Bool, a: Array<U32>, t: Array<U32>, +q: U32) -> Sc:
  match end:
    case True{}:
      Sc{a, t, q, 0, none(), True{}}
    case False{}:
      sc_w1(Array.get(U32, a, (q >> 5n : U32)), t, q)

# the next candidate of m, z bits on
def sc_cand(+z: Nat, a: Array<U32>, t: Array<U32>, +q: U32, +m: U32, +n: U32) -> Sc:
  +p = (q + U32.from_nat(z) : U32)
  sc_pre(pre_ok(a, t, p), p, U32.shrn(m, z), n)

def sc_step(zero: Bool, a: Array<U32>, t: Array<U32>, +q: U32, +m: U32, +end: U32, +n: U32) -> Sc:
  match zero:
    case True{}:
      +q2 = (((q + 31) >> 5n) << 5n : U32)
      sc_word(U32.is_le(end, q2), a, t, q2)
    case False{}:
      sc_cand(U32.ctz(m), a, t, q, m, n)

def sc_loop(fuel: Nat, st: Sc, +end: U32, +n: U32) -> Sc:
  match fuel, st:
    case 0n, r:
      r
    case 1n+p, Sc{a, t, q, +m, key, done}:
      match done:
        case True{}:
          Sc{a, t, q, m, key, True{}}
        case False{}:
          sc_loop(p, sc_step(U32.is_eq(m, 0), a, t, q, m, end, n), end, n)

def sc_fin(st: Sc) -> Fd:
  match st:
    case Sc{a, t, q, m, key, done}:
      Fd{a, key}

# Members' headers
# ----------------
# a header (gzip.bend's magic_at, its CRC16 right, 1024 bytes of the view
# after it) is a key too: the first bit after it

type Hd is Type:
  Hd{a: Array<U32>, v: U32, key: U32, done: Bool}

def fun(+lo: U32, +hi: U32, +s: U32) -> U32:
  (U32.shrn(lo, U32.to_nat(s)) .|. U32.shln((hi << 1n : U32), U32.to_nat((31 - s : U32))) : U32)

# 128 in the first byte of v where 1f 8b 08 starts (and maybe in later ones)
def hdrs(+v: U32, +w: U32) -> U32:
  +t = (((v .^. 522133279) .|. (fun(v, w, 8) .^. 2341178251)) .|. (fun(v, w, 16) .^. 134744072) : U32)
  (((t - 16843009) .&. U32.not(t)) .&. 2155905152 : U32)

def hd_ok(r: Array<U32> & Bool, +w: U32, +q: U32, +n: U32) -> Hd:
  (a, ok) = r
  match ok:
    case True{}:
      Hd{a, w, (q << 3n : U32), True{}}
    case False{}:
      Hd{a, w, none(), False{}}

def hd_fit(fit: Bool, a: Array<U32>, +w: U32, +p: U32, +q: U32, +n: U32) -> Hd:
  match fit:
    case True{}:
      hd_ok(Gzh.hcrc_at(a, p, q), w, q, n)
    case False{}:
      Hd{a, w, none(), False{}}

def hd_body(r: Array<U32> & U32, +w: U32, +p: U32, +n: U32) -> Hd:
  (a, +q) = r
  hd_fit(U32.is_le((q + 1024 : U32), n) && U32.is_lt(p, q), a, w, p, q, n)

def hd_magic(r: Array<U32> & Bool, +w: U32, +p: U32, +n: U32) -> Hd:
  (a, ok) = r
  match ok:
    case True{}:
      hd_body(Gzh.gz_body_at(a, p, n), w, p, n)
    case False{}:
      Hd{a, w, none(), False{}}

def hd_try(some: Bool, a: Array<U32>, +w: U32, +i: U32, +h: U32, +n: U32) -> Hd:
  match some:
    case True{}:
      +p = ((i << 2n) + (U32.from_nat(U32.ctz(h)) >> 3n) : U32)
      hd_magic(Gzh.magic_at(a, p), w, p, n)
    case False{}:
      Hd{a, w, none(), False{}}

def hd_step(r: Array<U32> & U32, +v: U32, +i: U32, +n: U32) -> Hd:
  (a, +w) = r
  +h = hdrs(v, w)
  hd_try(U32.is_ne(h, 0), a, w, i, h, n)

# k words from word i, v the first
def hd_loop(k: Nat, st: Hd, +i: U32, +n: U32) -> Hd:
  match k, st:
    case 0n, r:
      r
    case 1n+p, Hd{a, +v, key, done}:
      match done:
        case True{}:
          Hd{a, v, key, True{}}
        case False{}:
          hd_loop(p, hd_step(Array.get(U32, a, (i + 1 : U32)), v, i, n), (i + 1 : U32), n)

def hd_fin(h: Hd, +key: U32) -> Fd:
  match h:
    case Hd{a, v, k, done}:
      Fd{a, D.pick(done, k, key)}

def hd_first(r: Array<U32> & U32, +from: U32, +to: U32, +n: U32, +key: U32) -> Fd:
  (a, v) = r
  hd_fin(hd_loop(U32.to_nat((((to + 31) >> 5n) - (from >> 5n) : U32)), Hd{a, v, none(), False{}}, (from >> 5n : U32), n), key)

def with_hd(f: Fd, +from: U32, +end: U32, +n: U32) -> Fd:
  match f:
    case Fd{a, +key}:
      hd_first(Array.get(U32, a, (from >> 5n : U32)), from, D.pick(U32.is_lt(key, end), key, end), n, key)

# Exported: the first key in bits [from, end), from a multiple of 32, of
# the n bytes of a (at least 320 more of them after end), or none
def find(a: Array<U32>, +from: U32, +end: U32, +n: U32) -> Fd:
  with_hd(sc_fin(sc_loop(U32.to_nat((2 * (end - from) + 64 : U32)), sc_word(U32.is_le(end, from), a, kr_tab(), from), end, n)), from, end, n)
