# The inflater's output does not steer it (PROOF-PLAN.md in gralha-deflate,
# "Multi-member gzip"). D.blocks reads the same bits, ends at the same
# reader state and writes the same number of bytes whatever the output
# array holds or however small it is (an index past its end wraps): E
# erases the array from a state (Ie), and each function of the block loop
# that takes the array has a copy here without it (s.*). Q.f runs f once
# and hands back its result v with v == f(..) and E(v) == s.f(..): one run
# serves both facts, so the arrays and readers (used once) need no copy.
import Base
import ../../deflate/deflate.bend as D
import ../../byte-words/words.bend as Words

type Ie is Type:
  Ie{br: D.Br, cap: U32, pos: U32, last: Bool}

def E(st: D.Inf) -> Ie:
  match st:
    case D.Inf{br, out, cap, pos, last}:
      Ie{br, cap, pos, last}

type Ce is Type:
  Ce{st: Ie, hs: D.Hs, done: Bool}

def EC(c: D.Cd) -> Ce:
  match c:
    case D.Cd{st, hs, done}:
      Ce{E(st), hs, done}

# Sequencing: a run that ends in v (v == a, its erasure b), then g
def SEQ2(-A: Type, -B: Type, -e: A -> B, -g: A -> A, -sg: B -> B, -a: A, -b: B, -v: A, +hv: {v == a : A}, +he: {e(v) == b : B}, r: Sigma<&1, &1, A, w => {w == g(v) : A} & {e(w) == sg(e(v)) : B}>) -> Sigma<&1, &1, A, w => {w == g(a) : A} & {e(w) == sg(b) : B}>:
  match r:
    case (w, k):
      match k:
        case (+kv, +ke):
          (w, (Equal.trans(A, w, g(v), g(a), kv, Equal.cong(A, A, g, v, a, hv)), Equal.trans(B, e(w), sg(e(v)), sg(b), ke, Equal.cong(B, B, sg, e(v), b, he))))

def SEQ(-A: Type, -B: Type, -e: A -> B, -g: A -> A, -sg: B -> B, -a: A, -b: B, r: Sigma<&1, &1, A, v => {v == a : A} & {e(v) == b : B}>, q: @x: A -> Sigma<&1, &1, A, w => {w == g(x) : A} & {e(w) == sg(e(x)) : B}>) -> Sigma<&1, &1, A, w => {w == g(a) : A} & {e(w) == sg(b) : B}>:
  match r:
    case (v, h):
      match h:
        case (+hv, +he):
          SEQ2(A, B, e, g, sg, a, b, v, hv, he, q(v))

# Stored blocks
# -------------

def s.put(r: Array<U32> & U32, +pos: U32, +n: U32, +cap: U32, +at: U32, last: Bool) -> Ie:
  (a, b) = r
  Ie{D.Br{a, (pos + 1 : U32), n, 0, 0}, cap, (at + 1 : U32), last}

def Q.put(r: Array<U32> & U32, +pos: U32, +n: U32, out: Array<U32>, +cap: U32, +at: U32, last: Bool) -> Sigma<&1, &1, D.Inf, v => {v == D.stored_put(r, pos, n, out, cap, at, last) : D.Inf} & {E(v) == s.put(r, pos, n, cap, at, last) : Ie}>:
  match r:
    case (a, +b):
      (D.stored_put((a, b), pos, n, out, cap, at, last), ({==}, {==}))

def s.byte(br: D.Br, +cap: U32, +pos: U32, last: Bool) -> Ie:
  match br:
    case D.Br{a, p, n, buf, cnt}:
      +pp = p
      s.put(Words.byte_at(a, pp), pp, n, cap, pos, last)

def Q.byte(br: D.Br, out: Array<U32>, +cap: U32, +pos: U32, last: Bool) -> Sigma<&1, &1, D.Inf, v => {v == D.stored_byte(br, out, cap, pos, last) : D.Inf} & {E(v) == s.byte(br, cap, pos, last) : Ie}>:
  match br:
    case D.Br{a, +p, +n, +buf, +cnt}:
      Q.put(Words.byte_at(a, p), p, n, out, cap, pos, last)

def s.copy(n: Nat, st: Ie) -> Ie:
  match n, st:
    case 0n, r:
      r
    case 1n+p, Ie{br, cap, pos, last}:
      s.copy(p, s.byte(br, cap, pos, last))

def Q.copy(n: Nat, st: D.Inf) -> Sigma<&1, &1, D.Inf, v => {v == D.stored_copy(n, st) : D.Inf} & {E(v) == s.copy(n, E(st)) : Ie}>:
  match n, st:
    case 0n, D.Inf{br, out, +cap, +pos, last}:
      (D.Inf{br, out, cap, pos, last}, ({==}, {==}))
    case 1n+(+p), D.Inf{br, out, +cap, +pos, +last}:
      SEQ(D.Inf, Ie, E, x => D.stored_copy(p, x), x => s.copy(p, x), D.stored_byte(br, out, cap, pos, last), s.byte(br, cap, pos, last), Q.byte(br, out, cap, pos, last), x => Q.copy(p, x))

def s.word(r: Array<U32> & U32, +pos: U32, +n: U32, +cap: U32, +at: U32, last: Bool) -> Ie:
  (a, v) = r
  Ie{D.Br{a, (pos + 4 : U32), n, 0, 0}, cap, (at + 4 : U32), last}

def Q.word(r: Array<U32> & U32, +pos: U32, +n: U32, out: Array<U32>, +cap: U32, +at: U32, last: Bool) -> Sigma<&1, &1, D.Inf, v => {v == D.stored_word(r, pos, n, out, cap, at, last) : D.Inf} & {E(v) == s.word(r, pos, n, cap, at, last) : Ie}>:
  match r:
    case (a, +b):
      (D.stored_word((a, b), pos, n, out, cap, at, last), ({==}, {==}))

def s.word_at(br: D.Br, +cap: U32, +at: U32, last: Bool) -> Ie:
  match br:
    case D.Br{a, pos, n, buf, cnt}:
      +p = pos
      s.word(Words.le32_at(a, p), p, n, cap, at, last)

def Q.word_at(br: D.Br, out: Array<U32>, +cap: U32, +at: U32, last: Bool) -> Sigma<&1, &1, D.Inf, v => {v == D.stored_word_at(br, out, cap, at, last) : D.Inf} & {E(v) == s.word_at(br, cap, at, last) : Ie}>:
  match br:
    case D.Br{a, +p, +n, +buf, +cnt}:
      Q.word(Words.le32_at(a, p), p, n, out, cap, at, last)

def s.words(n: Nat, st: Ie) -> Ie:
  match n, st:
    case 0n, r:
      r
    case 1n+p, Ie{br, cap, pos, last}:
      s.words(p, s.word_at(br, cap, pos, last))

def Q.words(n: Nat, st: D.Inf) -> Sigma<&1, &1, D.Inf, v => {v == D.stored_words(n, st) : D.Inf} & {E(v) == s.words(n, E(st)) : Ie}>:
  match n, st:
    case 0n, D.Inf{br, out, +cap, +pos, last}:
      (D.Inf{br, out, cap, pos, last}, ({==}, {==}))
    case 1n+(+p), D.Inf{br, out, +cap, +pos, +last}:
      SEQ(D.Inf, Ie, E, x => D.stored_words(p, x), x => s.words(p, x), D.stored_word_at(br, out, cap, pos, last), s.word_at(br, cap, pos, last), Q.word_at(br, out, cap, pos, last), x => Q.words(p, x))

def s.room(+cap: U32, br: D.Br, +pos: U32, +len: U32, last: Bool) -> Ie:
  s.copy(U32.to_nat((len .&. 3 : U32)), s.words(U32.to_nat((len >> 2n : U32)), Ie{br, cap, pos, last}))

def Q.room(out: Array<U32>, +cap: U32, br: D.Br, +pos: U32, +len: U32, last: Bool) -> Sigma<&1, &1, D.Inf, v => {v == D.stored_room((out, cap), br, pos, len, last) : D.Inf} & {E(v) == s.room(cap, br, pos, len, last) : Ie}>:
  +j = U32.to_nat((len .&. 3 : U32))
  +k = U32.to_nat((len >> 2n : U32))
  SEQ(D.Inf, Ie, E, x => D.stored_copy(j, x), x => s.copy(j, x), D.stored_words(k, D.Inf{br, out, cap, pos, last}), s.words(k, Ie{br, cap, pos, last}), Q.words(k, D.Inf{br, out, cap, pos, last}), x => Q.copy(j, x))

def s.nlen(r: D.Br & U32, +cap: U32, +pos: U32, +len: U32, last: Bool) -> Ie:
  (br, nlen) = r
  s.room(cap, br, pos, len, last)

def Q.nlen(r: D.Br & U32, out: Array<U32>, +cap: U32, +pos: U32, +len: U32, last: Bool) -> Sigma<&1, &1, D.Inf, v => {v == D.stored_nlen(r, out, cap, pos, len, last) : D.Inf} & {E(v) == s.nlen(r, cap, pos, len, last) : Ie}>:
  match r:
    case (br, +nl):
      Q.room(out, cap, br, pos, len, last)

def s.len(r: D.Br & U32, +cap: U32, +pos: U32, last: Bool) -> Ie:
  (br, len) = r
  +l = len
  s.nlen(D.br_bitsx(16n, br), cap, pos, l, last)

def Q.len(r: D.Br & U32, out: Array<U32>, +cap: U32, +pos: U32, last: Bool) -> Sigma<&1, &1, D.Inf, v => {v == D.stored_len(r, out, cap, pos, last) : D.Inf} & {E(v) == s.len(r, cap, pos, last) : Ie}>:
  match r:
    case (br, +l):
      Q.nlen(D.br_bitsx(16n, br), out, cap, pos, l, last)

def s.stored(st: Ie) -> Ie:
  match st:
    case Ie{br, cap, pos, last}:
      s.len(D.br_bitsx(16n, D.br_align(br)), cap, pos, last)

def Q.stored(st: D.Inf) -> Sigma<&1, &1, D.Inf, v => {v == D.stored_block(st) : D.Inf} & {E(v) == s.stored(E(st)) : Ie}>:
  match st:
    case D.Inf{br, out, +cap, +pos, last}:
      Q.len(D.br_bitsx(16n, D.br_align(br)), out, cap, pos, last)

# Huffman blocks
# --------------

def s.emit(br: D.Br, lit: D.Huf, dst: D.Huf, +cap: U32, +pos: U32, +len: U32, last: Bool) -> Ce:
  Ce{Ie{br, cap, (pos + len : U32), last}, D.Hs{lit, dst}, False{}}

def s.dist_fin(r: D.Br & U32, lit: D.Huf, dst: D.Huf, +cap: U32, +pos: U32, +len: U32, last: Bool) -> Ce:
  (br, extra) = r
  s.emit(br, lit, dst, cap, pos, len, last)

def Q.dist_fin(r: D.Br & U32, lit: D.Huf, dst: D.Huf, out: Array<U32>, +cap: U32, +pos: U32, +len: U32, +dbase: U32, last: Bool) -> Sigma<&1, &1, D.Cd, v => {v == D.dist_fin(r, lit, dst, out, cap, pos, len, dbase, last) : D.Cd} & {EC(v) == s.dist_fin(r, lit, dst, cap, pos, len, last) : Ce}>:
  match r:
    case (br, +x):
      (D.dist_fin((br, x), lit, dst, out, cap, pos, len, dbase, last), ({==}, {==}))

def s.dist_sym(d: D.Hd, lit: D.Huf, +cap: U32, +pos: U32, +len: U32, last: Bool) -> Ce:
  match d:
    case D.Hd{br, dst, sym}:
      +c = sym
      s.dist_fin(D.br_bits(U32.to_nat((c >> 16n : U32)), br), lit, dst, cap, pos, len, last)

def Q.dist_sym(d: D.Hd, lit: D.Huf, out: Array<U32>, +cap: U32, +pos: U32, +len: U32, last: Bool) -> Sigma<&1, &1, D.Cd, v => {v == D.dist_sym(d, lit, out, cap, pos, len, last) : D.Cd} & {EC(v) == s.dist_sym(d, lit, cap, pos, len, last) : Ce}>:
  match d:
    case D.Hd{br, dst, +c}:
      Q.dist_fin(D.br_bits(U32.to_nat((c >> 16n : U32)), br), lit, dst, out, cap, pos, len, (c .&. 65535 : U32), last)

def s.len_fin(r: D.Br & U32, lit: D.Huf, dst: D.Huf, +cap: U32, +pos: U32, +lbase: U32, last: Bool) -> Ce:
  (br, extra) = r
  +x = extra
  s.dist_sym(D.huf_rdec(br, dst, True{}), lit, cap, pos, (lbase + x : U32), last)

def Q.len_fin(r: D.Br & U32, lit: D.Huf, dst: D.Huf, out: Array<U32>, +cap: U32, +pos: U32, +lbase: U32, last: Bool) -> Sigma<&1, &1, D.Cd, v => {v == D.len_fin(r, lit, dst, out, cap, pos, lbase, last) : D.Cd} & {EC(v) == s.len_fin(r, lit, dst, cap, pos, lbase, last) : Ce}>:
  match r:
    case (br, +x):
      Q.dist_sym(D.huf_rdec(br, dst, True{}), lit, out, cap, pos, (lbase + x : U32), last)

def s.len_sym(br: D.Br, lit: D.Huf, dst: D.Huf, +cap: U32, +pos: U32, +sym: U32, last: Bool) -> Ce:
  +c = sym
  s.len_fin(D.br_bits(U32.to_nat(((c >> 9n) .&. 7 : U32)), br), lit, dst, cap, pos, (c .&. 511 : U32), last)

def Q.len_sym(br: D.Br, lit: D.Huf, dst: D.Huf, out: Array<U32>, +cap: U32, +pos: U32, +sym: U32, last: Bool) -> Sigma<&1, &1, D.Cd, v => {v == D.len_sym(br, lit, dst, out, cap, pos, sym, last) : D.Cd} & {EC(v) == s.len_sym(br, lit, dst, cap, pos, sym, last) : Ce}>:
  +c = sym
  Q.len_fin(D.br_bits(U32.to_nat(((c >> 9n) .&. 7 : U32)), br), lit, dst, out, cap, pos, (c .&. 511 : U32), last)

def s.sym_run(lit_: Bool, eob: Bool, br: D.Br, lit: D.Huf, dst: D.Huf, +cap: U32, +pos: U32, +sym: U32, last: Bool) -> Ce:
  match lit_, eob:
    case True{}, k:
      Ce{Ie{br, cap, (pos + 1 : U32), last}, D.Hs{lit, dst}, False{}}
    case False{}, True{}:
      Ce{Ie{br, cap, pos, last}, D.Hs{lit, dst}, True{}}
    case False{}, False{}:
      s.len_sym(br, lit, dst, cap, pos, sym, last)

def Q.sym_run(lit_: Bool, eob: Bool, br: D.Br, lit: D.Huf, dst: D.Huf, out: Array<U32>, +cap: U32, +pos: U32, +sym: U32, last: Bool) -> Sigma<&1, &1, D.Cd, v => {v == D.sym_run(lit_, eob, br, lit, dst, out, cap, pos, sym, last) : D.Cd} & {EC(v) == s.sym_run(lit_, eob, br, lit, dst, cap, pos, sym, last) : Ce}>:
  match lit_, eob:
    case True{}, k:
      (D.sym_run(True{}, k, br, lit, dst, out, cap, pos, sym, last), ({==}, {==}))
    case False{}, True{}:
      (D.sym_run(False{}, True{}, br, lit, dst, out, cap, pos, sym, last), ({==}, {==}))
    case False{}, False{}:
      Q.len_sym(br, lit, dst, out, cap, pos, sym, last)

def s.sym_step(d: D.Hd, dst: D.Huf, +cap: U32, +pos: U32, last: Bool) -> Ce:
  match d:
    case D.Hd{br, lit, sym}:
      +v = sym
      s.sym_run(U32.is_lt(v, 256), U32.is_eq(v, 256), br, lit, dst, cap, pos, v, last)

def Q.sym_step(d: D.Hd, dst: D.Huf, out: Array<U32>, +cap: U32, +pos: U32, last: Bool) -> Sigma<&1, &1, D.Cd, v => {v == D.sym_step(d, dst, out, cap, pos, last) : D.Cd} & {EC(v) == s.sym_step(d, dst, cap, pos, last) : Ce}>:
  match d:
    case D.Hd{br, lit, +v}:
      Q.sym_run(U32.is_lt(v, 256), U32.is_eq(v, 256), br, lit, dst, out, cap, pos, v, last)

def s.code_step(st: Ie, hs: D.Hs) -> Ce:
  match st, hs:
    case Ie{br, cap, pos, last}, D.Hs{lit, dst}:
      s.sym_step(D.huf_rdec(br, lit, False{}), dst, cap, pos, last)

def Q.code_step(st: D.Inf, hs: D.Hs) -> Sigma<&1, &1, D.Cd, v => {v == D.code_step(st, hs) : D.Cd} & {EC(v) == s.code_step(E(st), hs) : Ce}>:
  match st, hs:
    case D.Inf{br, out, +cap, +pos, last}, D.Hs{lit, dst}:
      Q.sym_step(D.huf_rdec(br, lit, False{}), dst, out, cap, pos, last)

def s.codes(n: Nat, st: Ce) -> Ce:
  match n, st:
    case 0n, r:
      r
    case 1n+p, Ce{st, hs, done}:
      match done:
        case True{}:
          Ce{st, hs, True{}}
        case False{}:
          s.codes(p, s.code_step(st, hs))

def Q.codes(n: Nat, c: D.Cd) -> Sigma<&1, &1, D.Cd, v => {v == D.codes(n, c) : D.Cd} & {EC(v) == s.codes(n, EC(c)) : Ce}>:
  match n, c:
    case 0n, D.Cd{st, hs, done}:
      (D.Cd{st, hs, done}, ({==}, {==}))
    case 1n+(+p), D.Cd{st, hs, done}:
      match done:
        case True{}:
          (D.Cd{st, hs, True{}}, ({==}, {==}))
        case False{}:
          SEQ(D.Cd, Ce, EC, x => D.codes(p, x), x => s.codes(p, x), D.code_step(st, hs), s.code_step(E(st), hs), Q.code_step(st, hs), x => Q.codes(p, x))

def s.cd_inf(c: Ce) -> Ie:
  match c:
    case Ce{st, hs, done}:
      st

def s.huff_block(st: Ie, hs: D.Hs, +cap: U32) -> Ie:
  s.cd_inf(s.codes(U32.to_nat((cap + 1024 : U32)), Ce{st, hs, False{}}))

def EX(c: D.Cd) -> {E(D.cd_inf(c)) == s.cd_inf(EC(c)) : Ie}:
  match c:
    case D.Cd{st, hs, done}:
      {==}

def MAPC2(-a: D.Cd, -b: Ce, v: D.Cd, h: {v == a : D.Cd} & {EC(v) == b : Ce}) -> Sigma<&1, &1, D.Inf, w => {w == D.cd_inf(a) : D.Inf} & {E(w) == s.cd_inf(b) : Ie}>:
  match v:
    case D.Cd{st, hs, done}:
      match h:
        case (+hv, +he):
          (st, (Equal.cong(D.Cd, D.Inf, x => D.cd_inf(x), D.Cd{st, hs, done}, a, hv), Equal.cong(Ce, Ie, x => s.cd_inf(x), Ce{E(st), hs, done}, b, he)))

def MAPC(-a: D.Cd, -b: Ce, r: Sigma<&1, &1, D.Cd, v => {v == a : D.Cd} & {EC(v) == b : Ce}>) -> Sigma<&1, &1, D.Inf, w => {w == D.cd_inf(a) : D.Inf} & {E(w) == s.cd_inf(b) : Ie}>:
  match r:
    case (v, h):
      MAPC2(a, b, v, h)

def Q.huff_block(st: D.Inf, hs: D.Hs, +cap: U32) -> Sigma<&1, &1, D.Inf, v => {v == D.huff_block(st, hs, cap) : D.Inf} & {E(v) == s.huff_block(E(st), hs, cap) : Ie}>:
  +f = U32.to_nat((cap + 1024 : U32))
  MAPC(D.codes(f, D.Cd{st, hs, False{}}), s.codes(f, Ce{E(st), hs, False{}}), Q.codes(f, D.Cd{st, hs, False{}}))

def s.fixed(st: Ie) -> Ie:
  match st:
    case Ie{br, cap, pos, last}:
      +c = cap
      s.huff_block(Ie{br, c, pos, last}, D.fixed_rich(), c)

def Q.fixed(st: D.Inf) -> Sigma<&1, &1, D.Inf, v => {v == D.huff_fixed(st) : D.Inf} & {E(v) == s.fixed(E(st)) : Ie}>:
  match st:
    case D.Inf{br, out, +c, +pos, last}:
      Q.huff_block(D.Inf{br, out, c, pos, last}, D.fixed_rich(), c)

# Dynamic blocks: the tables are read and built before the array is met

def s.dyn_dist(r: Array<U32> & Array<U32>, br: D.Br, +nlit: U32, +ndist: U32, +cap: U32, +pos: U32, last: Bool) -> Ie:
  (lit_lens, dist_lens) = r
  s.huff_block(Ie{br, cap, pos, last}, D.Hs{D.rich_build(lit_lens, nlit, False{}), D.rich_build(dist_lens, ndist, True{})}, cap)

def Q.dyn_dist(r: Array<U32> & Array<U32>, br: D.Br, +nlit: U32, +ndist: U32, out: Array<U32>, +cap: U32, +pos: U32, last: Bool) -> Sigma<&1, &1, D.Inf, v => {v == D.dyn_dist(r, br, nlit, ndist, out, cap, pos, last) : D.Inf} & {E(v) == s.dyn_dist(r, br, nlit, ndist, cap, pos, last) : Ie}>:
  match r:
    case (ll, dl):
      Q.huff_block(D.Inf{br, out, cap, pos, last}, D.Hs{D.rich_build(ll, nlit, False{}), D.rich_build(dl, ndist, True{})}, cap)

def s.dyn_tables(r: D.Br & Array<U32>, +nlit: U32, +ndist: U32, +cap: U32, +pos: U32, last: Bool) -> Ie:
  (br, lens) = r
  s.dyn_dist(D.split_lens(ndist, lens, Array.new(U32, 5n, 0), nlit), br, nlit, ndist, cap, pos, last)

def Q.dyn_tables(r: D.Br & Array<U32>, +nlit: U32, +ndist: U32, out: Array<U32>, +cap: U32, +pos: U32, last: Bool) -> Sigma<&1, &1, D.Inf, v => {v == D.dyn_tables(r, nlit, ndist, out, cap, pos, last) : D.Inf} & {E(v) == s.dyn_tables(r, nlit, ndist, cap, pos, last) : Ie}>:
  match r:
    case (br, lens):
      Q.dyn_dist(D.split_lens(ndist, lens, Array.new(U32, 5n, 0), nlit), br, nlit, ndist, out, cap, pos, last)

def s.dyn_body(cl: D.Dy, +nlit: U32, +ndist: U32, +cap: U32, +pos: U32, last: Bool) -> Ie:
  match cl:
    case D.Dy{br, cl_lens, i, k, prev}:
      +total = (nlit + ndist : U32)
      s.dyn_tables(D.dy_lens(D.rl_loop(U32.to_nat((total + 1 : U32)), D.Dl{D.Dy{br, Array.new(U32, 9n, 0), 0, total, 0}, D.huf_build(cl_lens, 19, D.KP{}), True{}})), nlit, ndist, cap, pos, last)

def Q.dyn_body(cl: D.Dy, +nlit: U32, +ndist: U32, out: Array<U32>, +cap: U32, +pos: U32, last: Bool) -> Sigma<&1, &1, D.Inf, v => {v == D.dyn_body(cl, nlit, ndist, out, cap, pos, last) : D.Inf} & {E(v) == s.dyn_body(cl, nlit, ndist, cap, pos, last) : Ie}>:
  match cl:
    case D.Dy{br, cl_lens, +i, +k, +prev}:
      +total = (nlit + ndist : U32)
      Q.dyn_tables(D.dy_lens(D.rl_loop(U32.to_nat((total + 1 : U32)), D.Dl{D.Dy{br, Array.new(U32, 9n, 0), 0, total, 0}, D.huf_build(cl_lens, 19, D.KP{}), True{}})), nlit, ndist, out, cap, pos, last)

def s.dyn_hclen(r: D.Br & U32, +nlit: U32, +ndist: U32, +cap: U32, +pos: U32, last: Bool) -> Ie:
  (br, hclen) = r
  +h = hclen
  s.dyn_body(D.cl_lens(U32.to_nat((h + 4 : U32)), D.Dy{br, Array.new(U32, 5n, 0), 0, 0, 0}), nlit, ndist, cap, pos, last)

def Q.dyn_hclen(r: D.Br & U32, +nlit: U32, +ndist: U32, out: Array<U32>, +cap: U32, +pos: U32, last: Bool) -> Sigma<&1, &1, D.Inf, v => {v == D.dyn_hclen(r, nlit, ndist, out, cap, pos, last) : D.Inf} & {E(v) == s.dyn_hclen(r, nlit, ndist, cap, pos, last) : Ie}>:
  match r:
    case (br, +h):
      Q.dyn_body(D.cl_lens(U32.to_nat((h + 4 : U32)), D.Dy{br, Array.new(U32, 5n, 0), 0, 0, 0}), nlit, ndist, out, cap, pos, last)

def s.dyn_hdist(r: D.Br & U32, +nlit: U32, +cap: U32, +pos: U32, last: Bool) -> Ie:
  (br, hdist) = r
  +h = hdist
  s.dyn_hclen(D.br_bits(4n, br), nlit, (h + 1 : U32), cap, pos, last)

def Q.dyn_hdist(r: D.Br & U32, +nlit: U32, out: Array<U32>, +cap: U32, +pos: U32, last: Bool) -> Sigma<&1, &1, D.Inf, v => {v == D.dyn_hdist(r, nlit, out, cap, pos, last) : D.Inf} & {E(v) == s.dyn_hdist(r, nlit, cap, pos, last) : Ie}>:
  match r:
    case (br, +h):
      Q.dyn_hclen(D.br_bits(4n, br), nlit, (h + 1 : U32), out, cap, pos, last)

def s.dyn_hlit(r: D.Br & U32, +cap: U32, +pos: U32, last: Bool) -> Ie:
  (br, hlit) = r
  +h = hlit
  s.dyn_hdist(D.br_bits(5n, br), (h + 257 : U32), cap, pos, last)

def Q.dyn_hlit(r: D.Br & U32, out: Array<U32>, +cap: U32, +pos: U32, last: Bool) -> Sigma<&1, &1, D.Inf, v => {v == D.dyn_hlit(r, out, cap, pos, last) : D.Inf} & {E(v) == s.dyn_hlit(r, cap, pos, last) : Ie}>:
  match r:
    case (br, +h):
      Q.dyn_hdist(D.br_bits(5n, br), (h + 257 : U32), out, cap, pos, last)

def s.dyn(st: Ie) -> Ie:
  match st:
    case Ie{br, cap, pos, last}:
      s.dyn_hlit(D.br_bits(5n, br), cap, pos, last)

def Q.dyn(st: D.Inf) -> Sigma<&1, &1, D.Inf, v => {v == D.dyn_block(st) : D.Inf} & {E(v) == s.dyn(E(st)) : Ie}>:
  match st:
    case D.Inf{br, out, +cap, +pos, last}:
      Q.dyn_hlit(D.br_bits(5n, br), out, cap, pos, last)

# The block loop
# --------------

def s.block_run(stored: Bool, fixed: Bool, st: Ie) -> Ie:
  match stored, fixed:
    case True{}, k:
      s.stored(st)
    case False{}, True{}:
      s.fixed(st)
    case False{}, False{}:
      s.dyn(st)

def Q.block_run(stored: Bool, fixed: Bool, st: D.Inf) -> Sigma<&1, &1, D.Inf, v => {v == D.block_run(stored, fixed, st) : D.Inf} & {E(v) == s.block_run(stored, fixed, E(st)) : Ie}>:
  match stored, fixed:
    case True{}, k:
      Q.stored(st)
    case False{}, True{}:
      Q.fixed(st)
    case False{}, False{}:
      Q.dyn(st)

def s.block_head(r: D.Br & U32, +cap: U32, +pos: U32) -> Ie:
  (br, hd) = r
  +h = hd
  s.block_run(U32.is_eq((h >> 1n : U32), 0), U32.is_eq((h >> 1n : U32), 1), Ie{br, cap, pos, U32.is_eq((h .&. 1 : U32), 1)})

def Q.block_head(r: D.Br & U32, out: Array<U32>, +cap: U32, +pos: U32) -> Sigma<&1, &1, D.Inf, v => {v == D.block_head(r, out, cap, pos) : D.Inf} & {E(v) == s.block_head(r, cap, pos) : Ie}>:
  match r:
    case (br, +h):
      Q.block_run(U32.is_eq((h >> 1n : U32), 0), U32.is_eq((h >> 1n : U32), 1), D.Inf{br, out, cap, pos, U32.is_eq((h .&. 1 : U32), 1)})

def s.block(st: Ie) -> Ie:
  match st:
    case Ie{br, cap, pos, last}:
      s.block_head(D.br_bits(3n, br), cap, pos)

def Q.block(st: D.Inf) -> Sigma<&1, &1, D.Inf, v => {v == D.block(st) : D.Inf} & {E(v) == s.block(E(st)) : Ie}>:
  match st:
    case D.Inf{br, out, +cap, +pos, last}:
      Q.block_head(D.br_bits(3n, br), out, cap, pos)

def s.blocks(n: Nat, st: Ie) -> Ie:
  match n, st:
    case 0n, r:
      r
    case 1n+p, Ie{br, cap, pos, last}:
      match last:
        case True{}:
          Ie{br, cap, pos, True{}}
        case False{}:
          s.blocks(p, s.block(Ie{br, cap, pos, False{}}))

def Q.blocks(n: Nat, st: D.Inf) -> Sigma<&1, &1, D.Inf, v => {v == D.blocks(n, st) : D.Inf} & {E(v) == s.blocks(n, E(st)) : Ie}>:
  match n, st:
    case 0n, D.Inf{br, out, +cap, +pos, last}:
      (D.Inf{br, out, cap, pos, last}, ({==}, {==}))
    case 1n+(+p), D.Inf{br, out, +cap, +pos, last}:
      match last:
        case True{}:
          (D.Inf{br, out, cap, pos, True{}}, ({==}, {==}))
        case False{}:
          SEQ(D.Inf, Ie, E, x => D.blocks(p, x), x => s.blocks(p, x), D.block(D.Inf{br, out, cap, pos, False{}}), s.block(Ie{br, cap, pos, False{}}), Q.block(D.Inf{br, out, cap, pos, False{}}), x => Q.blocks(p, x))

def EB2(-a: D.Inf, -b: Ie, r: Sigma<&1, &1, D.Inf, v => {v == a : D.Inf} & {E(v) == b : Ie}>) -> {E(a) == b : Ie}:
  match r:
    case (v, h):
      match h:
        case (+hv, +he):
          Equal.trans(Ie, E(a), E(v), b, Equal.cong(D.Inf, Ie, x => E(x), a, v, Equal.sym(D.Inf, v, a, hv)), he)

# Exported: the block loop's erased result is the copy's, from the erased
# start: two runs from states that differ only in their output arrays end
# with the same reader, count and BFINAL
def EB(n: Nat, st: D.Inf) -> {E(D.blocks(n, st)) == s.blocks(n, E(st)) : Ie}:
  EB2(D.blocks(n, st), s.blocks(n, E(st)), Q.blocks(n, st))
