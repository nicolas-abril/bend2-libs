# gralha tar's core: every decision a bsdtar-style tar makes, in plain
# Bend, as a step machine. step(st, ans) takes the answer to the last
# request and returns the next request with the new state; a request is
# one dumb effect (a file's size, fill n bytes of a file into an array,
# append bytes of an array to the output, write a file, print a line).
# The real tar (bend2-tar-demo/tar.bend) is a driver that performs each
# request and feeds the answer back; run_create and run_extract below run
# the same step against a pure world, so a proof about them is a proof
# about the code the binary runs.
#
# It imports no effects, directly or not: the command line, the manifest,
# the batch layout and limits, the ustar headers, padding and trailer, the
# CRC, the compression, the gzip frame and the dictionary carry are all
# here.
#
# Create (c, cz): the archive is produced into bounded batches
# (Ustar.Gsrc says where the stream stands); file contents enter a batch
# by fill requests and leave by append requests: plain, the batch itself;
# gzip'd, the batch's CRC and its deflate parts, with the batch's last
# 32 KiB carried as the next one's dictionary. Extract and list (x, t):
# the archive is read whole (and gzip decoded in memory), and each member
# becomes a write (or a print). A plain list of a file reads only the
# headers, by fills at their offsets.
#
# Spelling notes: a def recurses only on itself and calls only defs above
# it, so a loop's decision rides in as a parameter its caller computes,
# and a stage that would loop back instead returns a request.
import Base
import ../byte-words/words.bend as Words
import ../crc32/crc32.bend as Crc32
import ../deflate/deflate.bend as Deflate
import ../gzip-frame/gzip.bend as Gzip
import ../ustar/ustar.bend as Ustar

def pick(c: Bool, a: U32, b: U32) -> U32:
  match c:
    case True{}:
      a
    case False{}:
      b

# Words
# -----

# split at the first space: (word, rest); space says whether s starts with one
def word(s: String, acc: String, space: Bool) -> String & String:
  match s, space:
    case rest, True{}:
      (Ustar.srev(acc, ""), Ustar.sdrop(1n, rest))
    case SNil{}, False{}:
      (Ustar.srev(acc, ""), "")
    case SCon{h, t}, False{}:
      +t2 = t
      word(t2, SCon{h, acc}, Ustar.head_is(t2, 32))

# Keep the last word and stop once no unparsed input remains. Without the
# SNil branch, a generous safety bound would manufacture empty words up to the
# bound on every invocation.
def split(n: Nat, w: String & String) -> List<&2, String>:
  match n, w:
    case 0n, rest:
      []
    case 1n+p, (h, SNil{}):
      [h]
    case 1n+p, (h, SCon{x, xs}):
      +r : String = SCon{x, xs}
      h <> split(p, word(r, "", Ustar.head_is(r, 32)))

def head_empty(l: List<&2, String>) -> Bool:
  match l:
    case Nil{}:
      False{}
    case Con{h, t}:
      String.eq(h, "")

# drops the empty words; e says whether l starts with one
def nonempty(l: List<&2, String>, e: Bool) -> List<&2, String>:
  match l, e:
    case Nil{}, k:
      []
    case Con{h, t}, True{}:
      +t2 = t
      nonempty(t2, head_empty(t2))
    case Con{h, t}, False{}:
      +t2 = t
      h <> nonempty(t2, head_empty(t2))

def words(+s: String) -> List<&2, String>:
  +l = split(4096n, word(s, "", Ustar.head_is(s, 32)))
  nonempty(l, head_empty(l))

def path_pick(f: String, dash: Bool, dev: String) -> String:
  match dash:
    case True{}:
      dev
    case False{}:
      f

def path_in(+f: String) -> String:
  path_pick(f, String.eq(f, "-"), "/dev/stdin")

def path_out(+f: String) -> String:
  path_pick(f, String.eq(f, "-"), "/dev/stdout")

# Command line
# ------------
# mode 0 none, 1 create, 2 extract, 3 list, 4 bad; "-f" in file until the
# archive name fills it; level is gzip's 0-9, 6 unless a digit flag says

type Opts is Data:
  Opts{mode: U32, gz: Bool, verbose: Bool, file: String, level: U32}

def flag(o: Opts, c: Bool, x: Bool, t: Bool, z: Bool, v: Bool, f: Bool) -> Opts:
  match o, c, x, t, z, v, f:
    case Opts{mode, gz, verbose, file, level}, True{}, k1, k2, k3, k4, k5:
      Opts{1, gz, verbose, file, level}
    case Opts{mode, gz, verbose, file, level}, False{}, True{}, k2, k3, k4, k5:
      Opts{2, gz, verbose, file, level}
    case Opts{mode, gz, verbose, file, level}, False{}, False{}, True{}, k3, k4, k5:
      Opts{3, gz, verbose, file, level}
    case Opts{mode, gz, verbose, file, level}, False{}, False{}, False{}, True{}, k4, k5:
      Opts{mode, True{}, verbose, file, level}
    case Opts{mode, gz, verbose, file, level}, False{}, False{}, False{}, False{}, True{}, k5:
      Opts{mode, gz, True{}, file, level}
    case Opts{mode, gz, verbose, file, level}, False{}, False{}, False{}, False{}, False{}, True{}:
      Opts{mode, gz, verbose, "-f", level}
    case Opts{mode, gz, verbose, file, level}, False{}, False{}, False{}, False{}, False{}, False{}:
      Opts{4, gz, verbose, file, level}

def level_set(o: Opts, +l: U32) -> Opts:
  match o:
    case Opts{mode, gz, verbose, file, level}:
      Opts{mode, gz, verbose, file, l}

def flag_digit(+c: U32, o: Opts, digit: Bool) -> Opts:
  match digit:
    case True{}:
      level_set(o, (c - 48 : U32))
    case False{}:
      flag(o, U32.is_eq(c, 99), U32.is_eq(c, 120), U32.is_eq(c, 116), U32.is_eq(c, 122), U32.is_eq(c, 118), U32.is_eq(c, 102))

def flags(s: String, o: Opts) -> Opts:
  match s:
    case SNil{}:
      o
    case SCon{Chr{c}, t}:
      +cc = c
      flags(t, flag_digit(cc, o, (cc >= 48 : U32) && (cc <= 57 : U32)))

def take_file(o: Opts, args: List<&2, String>, wants: Bool) -> Opts & List<&2, String>:
  match o, args, wants:
    case rest, more, False{}:
      (rest, more)
    case Opts{mode, gz, verbose, file, level}, Nil{}, True{}:
      (Opts{4, gz, verbose, "", level}, [])
    case Opts{mode, gz, verbose, file, level}, Con{h, t}, True{}:
      (Opts{mode, gz, verbose, h, level}, t)

def wants_file(o: Opts) -> Opts & Bool:
  match o:
    case Opts{mode, gz, verbose, file, level}:
      +f = file
      (Opts{mode, gz, verbose, f, level}, String.eq(f, "-f"))

def take_file_at(w: Opts & Bool, args: List<&2, String>) -> Opts & List<&2, String>:
  (o, wants) = w
  take_file(o, args, wants)

def strip_dash(s: String, dash: Bool) -> String:
  match s, dash:
    case SCon{h, t}, True{}:
      t
    case rest, False{}:
      rest
    case SNil{}, True{}:
      SNil{}

def parse(args: List<&2, String>) -> Opts & List<&2, String>:
  match args:
    case Nil{}:
      (Opts{4, False{}, False{}, "", 6}, [])
    case Con{h, t}:
      +s = h
      take_file_at(wants_file(flags(strip_dash(s, Ustar.head_is(s, 45)), Opts{0, False{}, False{}, "", 6})), t)

def args_list(xs: List<String>) -> List<&2, String>:
  match xs:
    case Nil{}:
      []
    case Con{h, t}:
      h <> args_list(t)

# The dictionary carry
# --------------------
# 8192 words from byte off of src into dst from word 0. Aligned, each word
# moves as is; else each word joins two source words, the high bytes of lo
# (lo / d, d = 2^sh) under the low bytes of hi (hi * m, m = 2^(32 - sh)),
# sh the offset's bit lane.

type Gc is Type:
  Gc{src: Array<U32>, dict: Array<U32>}

def cw_step(r: Array<U32> & U32, dst: Array<U32>, +k: U32) -> Gc:
  (s, v) = r
  Gc{s, Array.set(U32, dst, k, v)}

def cw_loop(n: Nat, st: Gc, +q: U32, +k: U32) -> Gc:
  match n, st:
    case 0n, r:
      r
    case 1n+p, Gc{s, t}:
      cw_loop(p, cw_step(Array.get(U32, s, (q + k : U32)), t, k), q, (k + 1 : U32))

type Cp is Type:
  Cp{src: Array<U32>, dst: Array<U32>, lo: U32}

def cs_step(r: Array<U32> & U32, dst: Array<U32>, +lo: U32, +k: U32, +d: U32, +m: U32) -> Cp:
  (s, hi) = r
  +h = hi
  Cp{s, Array.set(U32, dst, k, (lo / d + h * m : U32)), h}

def cs_loop(n: Nat, st: Cp, +q: U32, +k: U32, +d: U32, +m: U32) -> Cp:
  match n, st:
    case 0n, r:
      r
    case 1n+p, Cp{s, t, lo}:
      cs_loop(p, cs_step(Array.get(U32, s, (q + k + 1 : U32)), t, lo, k, d, m), q, (k + 1 : U32), d, m)

def cs_gc(st: Cp) -> Gc:
  match st:
    case Cp{s, t, lo}:
      Gc{s, t}

def cs_first(r: Array<U32> & U32, dst: Array<U32>, +q: U32, +sh: U32) -> Gc:
  (s, lo) = r
  cs_gc(cs_loop(8192n, Cp{s, dst, lo}, q, 0, U32.shln(1, U32.to_nat(sh)), U32.shln(1, U32.to_nat((32 - sh : U32)))))

def carry_go(src: Array<U32>, +off: U32, dst: Array<U32>, aligned: Bool) -> Gc:
  match aligned:
    case True{}:
      cw_loop(8192n, Gc{src, dst}, (off >> 2n : U32), 0)
    case False{}:
      cs_first(Array.get(U32, src, (off >> 2n : U32)), dst, (off >> 2n : U32), ((off .&. 3) << 3n : U32))

def carry_copy(src: Array<U32>, +off: U32, dst: Array<U32>) -> Gc:
  carry_go(src, off, dst, U32.is_eq((off .&. 3 : U32), 0))

def gc_pair(g: Gc) -> Array<U32> & Array<U32>:
  match g:
    case Gc{s, t}:
      (s, t)

# Batches
# -------
# Four chunks (deflate's parallel unit, 253952 bytes) per worker, at most
# 60 (clamped before multiplying, so no worker count wraps to 0), keep the
# current wave bounded while leaving enough independent work to balance
# heterogeneous cores and uneven input. A batch holds the 32 KiB
# dictionary and then the payload; plain batches hold no dictionary.

def batch_chunk_budget(+workers: U32) -> U32:
  +w = pick(U32.is_eq(workers, 0), 1, workers)
  pick(U32.is_gt(w, 15), 60, (w * 4 : U32))

def batch_depth(+chunks: U32) -> U32:
  Words.fit(31n, 0, (((32768 + chunks * 253952 : U32) + 3 : U32) / 4 + 3 : U32), False{})

def batch_cap(+depth: U32) -> U32:
  U32.shln(1, U32.to_nat(depth))

def batch_new(+depth: U32, +cap: U32) -> Words.Sink:
  Words.Sink{Array.new(U32, U32.to_nat(depth), 0), cap, 0}

# The machine
# -----------

# What the machine asks for: each is one effect.
#   QArgs: the command line (AArgs); QEnv: an environment variable (AEnv);
#   QThreads: the worker count (ANum).
#   QSize: a file's byte count (ANum).
#   QRead: a whole file, packed (AData).
#   QFill: n bytes of file name from byte off into a from byte start; a
#     comes back (AArr).
#   QPut: a's n bytes from byte start, as the whole of file name (AArr).
#   QAppend: the same, appended to name ("/dev/stdout": the standard
#     output) (AArr).
#   QSay, QPrint: a line to stderr, stdout (AGo).
#   QDie: exit 1 with the line; QDone: exit 0.
type Req is Type:
  QArgs{}
  QEnv{name: String}
  QThreads{}
  QSize{name: String}
  QRead{name: String}
  QFill{name: String, off: U32, a: Array<U32>, start: U32, n: U32}
  QPut{name: String, a: Array<U32>, start: U32, n: U32}
  QAppend{name: String, a: Array<U32>, start: U32, n: U32}
  QSay{line: String}
  QPrint{line: String}
  QDie{line: String}
  QDone{}

type Ans is Type:
  AGo{}
  AArgs{args: List<String>}
  AEnv{r: Result<&1, &1, U32 & String, String>}
  ANum{n: U32}
  AData{r: Array<U32> & U32}
  AArr{a: Array<U32>}

# a create's settings: out is the archive's path, payload a batch's bytes
type Cfg is Data:
  Cfg{gz: Bool, verbose: Bool, out: String, level: U32, depth: U32, cap: U32, payload: U32}

def cfg_gz(+c: Cfg) -> Bool:
  match c:
    case Cfg{gz, verbose, out, level, depth, cap, payload}:
      gz

def cfg_verbose(+c: Cfg) -> Bool:
  match c:
    case Cfg{gz, verbose, out, level, depth, cap, payload}:
      verbose

def cfg_out(+c: Cfg) -> String:
  match c:
    case Cfg{gz, verbose, out, level, depth, cap, payload}:
      out

def cfg_level(+c: Cfg) -> U32:
  match c:
    case Cfg{gz, verbose, out, level, depth, cap, payload}:
      level

def cfg_depth(+c: Cfg) -> U32:
  match c:
    case Cfg{gz, verbose, out, level, depth, cap, payload}:
      depth

def cfg_cap(+c: Cfg) -> U32:
  match c:
    case Cfg{gz, verbose, out, level, depth, cap, payload}:
      cap

def cfg_payload(+c: Cfg) -> U32:
  match c:
    case Cfg{gz, verbose, out, level, depth, cap, payload}:
      payload

# what follows a gzip batch's parts: the trailer (the last batch), or the
# next batch, seeded with the carried dictionary words
type After is Type:
  KTrailer{crc: U32, total: U32}
  KNext{src: Ustar.Gsrc, dict: Array<U32>, crc: U32, total: U32}

# The state between a request and its answer. dict is the bytes of
# dictionary at the head of the batch, crc the CRC of the payload so far
# and total its size; fuel bounds a batch's fill (as Ustar's fill) and a
# walk (by the archive's block count).
type St is Type:
  SArgs{}
  SEnv{}
  SThreads{names: List<&2, String>, gz: Bool, verbose: Bool, out: String, level: U32}
  SMan{name: String, rest: List<&2, String>, acc: List<&1, Ustar.Tm>, cfg: Cfg}
  SManSay{rest: List<&2, String>, acc: List<&1, Ustar.Tm>, cfg: Cfg}
  SCreated{members: List<&1, Ustar.Tm>, cfg: Cfg}
  SHead{members: List<&1, Ustar.Tm>, cfg: Cfg}
  SFillW{fuel: Nat, more: Bool, src: Ustar.Gsrc, cap: U32, pos: U32, dict: U32, crc: U32, total: U32, cfg: Cfg}
  SPlainW{src: Ustar.Gsrc, done: Bool, cfg: Cfg}
  SParts{parts: List<&1, Words.Sink>, k: After, cfg: Cfg}
  SXRead{gz: Bool, extract: Bool, verbose: Bool}
  SWalk{fuel: Nat, a: Array<U32>, off: U32, size: U32, n: U32, extract: Bool, verbose: Bool}
  SXSay{fuel: Nat, a: Array<U32>, name: String, off: U32, size: U32, n: U32, extract: Bool, verbose: Bool}
  SXPut{fuel: Nat, off: U32, size: U32, n: U32, extract: Bool, verbose: Bool}
  SLSize{path: String}
  SLFirst{path: String, n: U32, got: U32}
  SLNext{fuel: Nat, off: U32, path: String, n: U32}
  SLHdr{fuel: Nat, off: U32, path: String, n: U32, got: U32}
  SEnd{}

type Go is Type:
  Go{q: Req, st: St}

def finish() -> Go:
  Go{QDone{}, SEnd{}}

def usage() -> Go:
  Go{QDie{"usage: tar -{c|x|t}[zv0-9]f FILE [files..]"}, SEnd{}}

# Create
# ------

# A batch's fill: the stream into ob up to limit bytes. It stops at the
# first member data (FNeed: a fill request, then the rest of the fill), or
# when the batch is full or the stream done (FFull). A header is written
# whole, so a pad goes on only when the header after it fits: the batch
# never passes limit. (When every batch so far ended on its size, headers
# sit at multiples of 512 past dict, as limit does, so this is the same
# test; a batch ended by its fuel mid-member shifts them.)
type Fs is Type:
  FNeed{fuel: Nat, more: Bool, src: Ustar.Gsrc, name: String, at: U32, a: Array<U32>, start: U32, n: U32, cap: U32, pos: U32}
  FFull{bt: Ustar.Bt}

def fill_go(fuel: Nat, more: Bool, src: Ustar.Gsrc, ob: Words.Sink, +limit: U32) -> Fs:
  match fuel, more, src, ob:
    case f, m, Ustar.GDone{}, out:
      FFull{Ustar.Bt{Ustar.GDone{}, out, True{}}}
    case f, False{}, s, out:
      FFull{Ustar.Bt{s, out, False{}}}
    case 0n, True{}, s, out:
      FFull{Ustar.Bt{s, out, False{}}}
    case 1n+p, True{}, Ustar.GFiles{Nil{}}, out:
      fill_go(p, True{}, Ustar.GZero{1024}, out, limit)
    case 1n+p, True{}, Ustar.GFiles{Con{Ustar.Tm{name, size}, rest}}, Words.Sink{a, cap, pos}:
      +nm = name
      +sz = size
      +pp = pos
      +next = (pp + 512 : U32)
      fill_go(p, U32.is_lt(next, limit), Ustar.GData{nm, sz, 0, rest}, Words.put_str(Ustar.header(nm, sz), Words.Sink{a, cap, pp}), limit)
    case 1n+p, True{}, Ustar.GData{name, size, at, rest}, Words.Sink{a, cap, pos}:
      +nm = name
      +sz = size
      +aa = at
      +pp = pos
      +take = pick(U32.is_lt((sz - aa : U32), (limit - pp : U32)), (sz - aa : U32), (limit - pp : U32))
      +next_at = (aa + take : U32)
      +next_pos = (pp + take : U32)
      FNeed{p, U32.is_lt(next_pos, limit), Ustar.gs_data_next(nm, sz, next_at, rest, U32.is_eq(next_at, sz)), nm, aa, a, pp, take, cap, next_pos}
    case 1n+p, True{}, Ustar.GPad{rest, left}, Words.Sink{a, cap, pos}:
      +ll = left
      +pp = pos
      +take = pick(U32.is_lt(ll, (limit - pp : U32)), ll, (limit - pp : U32))
      +next_left = (ll - take : U32)
      +next_pos = (pp + take : U32)
      fill_go(p, U32.is_le((next_pos + 512 : U32), limit), Ustar.gs_pad_next(rest, next_left, U32.is_eq(next_left, 0)), Words.Sink{a, cap, next_pos}, limit)
    case 1n+p, True{}, Ustar.GZero{left}, Words.Sink{a, cap, pos}:
      +ll = left
      +pp = pos
      +take = pick(U32.is_lt(ll, (limit - pp : U32)), ll, (limit - pp : U32))
      +next_left = (ll - take : U32)
      +next_pos = (pp + take : U32)
      fill_go(p, U32.is_lt(next_pos, limit), Ustar.gs_zero_next(next_left, U32.is_eq(next_left, 0)), Words.Sink{a, cap, next_pos}, limit)

# the first of a gzip batch's parts (an empty write if there is none)
def emit_first(parts: List<&1, Words.Sink>, k: After, +cfg: Cfg) -> Go:
  match parts:
    case Nil{}:
      Go{QAppend{cfg_out(cfg), Array.new(U32, 2n, 0), 0, 0}, SParts{[], k, cfg}}
    case Con{Words.Sink{a, cap, pos}, t}:
      Go{QAppend{cfg_out(cfg), a, 0, pos}, SParts{t, k, cfg}}

def batch_carry(g: Gc, src: Ustar.Gsrc, +crc: U32, +dd: U32, +nn: U32, +total: U32, +cfg: Cfg) -> Go:
  match g:
    case Gc{a, dw}:
      emit_first(Deflate.parts_list(Deflate.compress(a, dd, nn, cfg_level(cfg), False{}), []), KNext{src, dw, crc, total}, cfg)

# the last batch compresses as final; another first carries its last
# 32 KiB, then compresses
def batch_fin(done: Bool, a: Array<U32>, src: Ustar.Gsrc, +crc: U32, +dd: U32, +nn: U32, +pp: U32, +total: U32, +cfg: Cfg) -> Go:
  match done:
    case True{}:
      emit_first(Deflate.parts_list(Deflate.compress(a, dd, nn, cfg_level(cfg), True{}), []), KTrailer{crc, total}, cfg)
    case False{}:
      batch_carry(carry_copy(a, (pp - 32768 : U32), Array.new(U32, 13n, 0)), src, crc, dd, nn, total, cfg)

def batch_gz(r: Array<U32> & U32, src: Ustar.Gsrc, done: Bool, +dd: U32, +nn: U32, +pp: U32, +total: U32, +cfg: Cfg) -> Go:
  (a, crc) = r
  batch_fin(done, a, src, crc, dd, nn, pp, total, cfg)

# a full batch: plain, it is the output; gzip'd, its payload (after dd
# bytes of dictionary) is checked and compressed
def batch_mode(gz: Bool, bt: Ustar.Bt, +dict: U32, +crc: U32, +total: U32, +cfg: Cfg) -> Go:
  match gz, bt:
    case False{}, Ustar.Bt{src, Words.Sink{a, cap, pos}, done}:
      Go{QAppend{cfg_out(cfg), a, 0, pos}, SPlainW{src, done, cfg}}
    case True{}, Ustar.Bt{src, Words.Sink{a, cap, pos}, done}:
      +pp = pos
      +nn = (pp - dict : U32)
      batch_gz(Crc32.fast(a, dict, nn, crc), src, done, dict, nn, pp, (total + nn : U32), cfg)

def fill_next(fs: Fs, +dict: U32, +crc: U32, +total: U32, +cfg: Cfg) -> Go:
  match fs:
    case FNeed{fuel, more, src, name, at, a, start, n, cap, pos}:
      Go{QFill{name, at, a, start, n}, SFillW{fuel, more, src, cap, pos, dict, crc, total, cfg}}
    case FFull{bt}:
      batch_mode(cfg_gz(cfg), bt, dict, crc, total, cfg)

def fill_start(src: Ustar.Gsrc, ob: Words.Sink, +dict: U32, +crc: U32, +total: U32, +cfg: Cfg) -> Go:
  fill_next(fill_go(16384n, True{}, src, ob, (dict + cfg_payload(cfg) : U32)), dict, crc, total, cfg)

def trailer_go(ob: Words.Sink, +cfg: Cfg) -> Go:
  match ob:
    case Words.Sink{a, cap, pos}:
      Go{QAppend{cfg_out(cfg), a, 0, pos}, SEnd{}}

def seed_go(r: Array<U32> & Array<U32>, src: Ustar.Gsrc, +crc: U32, +total: U32, +cfg: Cfg) -> Go:
  (dw, dst) = r
  fill_start(src, Words.Sink{dst, cfg_cap(cfg), 32768}, 32768, crc, total, cfg)

# the next part; after the last, the trailer or the next batch
def parts_next(parts: List<&1, Words.Sink>, k: After, +cfg: Cfg) -> Go:
  match parts, k:
    case Con{Words.Sink{a, cap, pos}, t}, kk:
      Go{QAppend{cfg_out(cfg), a, 0, pos}, SParts{t, kk, cfg}}
    case Nil{}, KTrailer{crc, total}:
      trailer_go(Gzip.trailer(Words.sink_new(), crc, total), cfg)
    case Nil{}, KNext{src, dw, crc, total}:
      seed_go(gc_pair(carry_copy(dw, 0, Array.new(U32, U32.to_nat(cfg_depth(cfg)), 0))), src, crc, total, cfg)

def plain_next(done: Bool, src: Ustar.Gsrc, +cfg: Cfg) -> Go:
  match done:
    case True{}:
      finish()
    case False{}:
      fill_start(src, batch_new(cfg_depth(cfg), cfg_cap(cfg)), 0, 0, 0, cfg)

def first_batch(members: List<&1, Ustar.Tm>, +cfg: Cfg) -> Go:
  fill_start(Ustar.GFiles{members}, batch_new(cfg_depth(cfg), cfg_cap(cfg)), 0, 0, 0, cfg)

def head_go(ob: Words.Sink, members: List<&1, Ustar.Tm>, +cfg: Cfg) -> Go:
  match ob:
    case Words.Sink{a, cap, pos}:
      Go{QAppend{cfg_out(cfg), a, 0, pos}, SHead{members, cfg}}

# the archive's body: the gzip header first, if gzip'd
def begin_body(gz: Bool, members: List<&1, Ustar.Tm>, +cfg: Cfg) -> Go:
  match gz:
    case True{}:
      head_go(Gzip.header(Words.sink_new(), cfg_level(cfg)), members, cfg)
    case False{}:
      first_batch(members, cfg)

# the output starts empty (the standard output is left as it is)
def begin(stdout: Bool, members: List<&1, Ustar.Tm>, +cfg: Cfg) -> Go:
  match stdout:
    case True{}:
      begin_body(cfg_gz(cfg), members, cfg)
    case False{}:
      Go{QPut{cfg_out(cfg), Array.new(U32, 2n, 0), 0, 0}, SCreated{members, cfg}}

# the manifest: each name's size, in order, before any output
def man_next(names: List<&2, String>, acc: List<&1, Ustar.Tm>, +cfg: Cfg) -> Go:
  match names:
    case Nil{}:
      begin(String.eq(cfg_out(cfg), "/dev/stdout"), List.reverse(&1, Ustar.Tm, acc), cfg)
    case Con{h, t}:
      +name = h
      Go{QSize{name}, SMan{name, t, acc, cfg}}

def man_got(verbose: Bool, +name: String, +size: U32, rest: List<&2, String>, acc: List<&1, Ustar.Tm>, +cfg: Cfg) -> Go:
  match verbose:
    case True{}:
      Go{QSay{"a " ++ name}, SManSay{rest, Ustar.Tm{name, size} <> acc, cfg}}
    case False{}:
      man_next(rest, Ustar.Tm{name, size} <> acc, cfg)

def create_cfg(names: List<&2, String>, gz: Bool, verbose: Bool, +out: String, +level: U32, +threads: U32) -> Go:
  +chunks = batch_chunk_budget(threads)
  +depth = batch_depth(chunks)
  man_next(names, [], Cfg{gz, verbose, out, level, depth, batch_cap(depth), (chunks * 253952 : U32)})

# tar c into out (a path; "/dev/stdout" for the standard output)
def create_start(names: List<&2, String>, gz: Bool, verbose: Bool, +out: String, +level: U32) -> Go:
  Go{QThreads{}, SThreads{names, gz, verbose, out, level}}

# Extract and list
# ----------------

def next_off(+off: U32, +size: U32) -> U32:
  (off + 512 + size + Ustar.padding(size) : U32)

def walk_emit(extract: Bool, dir: Bool, verbose: Bool, p: Nat, a: Array<U32>, +name: String, +size: U32, +off: U32, +n: U32) -> Go:
  match extract, dir, verbose:
    case False{}, d, v:
      Go{QPrint{name}, SWalk{p, a, off, size, n, False{}, v}}
    case True{}, True{}, v:
      Go{QSay{"tar: skipping directory " ++ name ++ " (no mkdir)"}, SWalk{p, a, off, size, n, True{}, v}}
    case True{}, False{}, True{}:
      Go{QSay{"x " ++ name}, SXSay{p, a, name, off, size, n, True{}, True{}}}
    case True{}, False{}, False{}:
      Go{QPut{name, a, (off + 512 : U32), size}, SXPut{p, off, size, n, True{}, False{}}}

def walk_live(end: Bool, p: Nat, a: Array<U32>, +name: String, +size: U32, +kind: U32, +off: U32, +n: U32, +extract: Bool, +verbose: Bool) -> Go:
  match end:
    case True{}:
      finish()
    case False{}:
      walk_emit(extract, U32.is_eq(kind, 53), verbose, p, a, name, size, off, n)

# each member of the archive (n bytes of a) from the header h on
def walk_next(fuel: Nat, h: Ustar.Hdr, +n: U32, +extract: Bool, +verbose: Bool) -> Go:
  match fuel, h:
    case 0n, k:
      finish()
    case 1n+p, Ustar.Hdr{a, name, size, kind, off, end}:
      walk_live(end, p, a, name, size, kind, off, n, extract, verbose)

def walk_start(r: Array<U32> & U32, +extract: Bool, +verbose: Bool) -> Go:
  (a, n) = r
  +nn = n
  walk_next(U32.to_nat((nn / 512 + 1 : U32)), Ustar.header_at(a, 0, nn), nn, extract, verbose)

def walk_peek(r: Array<U32> & Bool, +n: U32, gz: Bool, extract: Bool, verbose: Bool) -> Go:
  (a, magic) = r
  walk_start(Gzip.decode_if(a, n, gz || magic), extract, verbose)

# gzip'd input is detected by its magic, as bsdtar does, with or without z
def walk_in(r: Array<U32> & U32, gz: Bool, extract: Bool, verbose: Bool) -> Go:
  (a, n) = r
  walk_peek(Gzip.is_gzip(a), n, gz, extract, verbose)

# A plain archive in a file is listed one header at a time: a 512-byte fill
# at each header's offset, so the payloads are never read.
def ls_live(end: Bool, p: Nat, +name: String, +size: U32, +off: U32, +path: String, +n: U32) -> Go:
  match end:
    case True{}:
      finish()
    case False{}:
      Go{QPrint{name}, SLNext{p, next_off(off, size), path, n}}

def ls_next(fuel: Nat, h: Ustar.Hdr, +off: U32, +path: String, +n: U32) -> Go:
  match fuel, h:
    case 0n, k:
      finish()
    case 1n+p, Ustar.Hdr{a, name, size, kind, hoff, end}:
      ls_live(end, p, name, size, off, path, n)

def ls_fill(fuel: Nat, +off: U32, +path: String, +n: U32) -> Go:
  +take = pick(U32.is_lt(off, n), pick(U32.is_lt((n - off : U32), 512), (n - off : U32), 512), 0)
  Go{QFill{path, off, Array.new(U32, 8n, 0), 0, take}, SLHdr{fuel, off, path, n, take}}

def ls_magic(magic: Bool, a: Array<U32>, +path: String, +n: U32, +got: U32) -> Go:
  match magic:
    case True{}:
      Go{QRead{path}, SXRead{True{}, False{}, False{}}}
    case False{}:
      ls_next(U32.to_nat((n / 256 + 4 : U32)), Ustar.header_at(a, 0, got), 0, path, n)

def ls_first(r: Array<U32> & Bool, +path: String, +n: U32, +got: U32) -> Go:
  (a, magic) = r
  ls_magic(magic, a, path, n, got)

def ls_start(+path: String, +n: U32) -> Go:
  +take = pick(U32.is_lt(n, 512), n, 512)
  Go{QFill{path, 0, Array.new(U32, 8n, 0), 0, take}, SLFirst{path, n, take}}

# Start
# -----

def list_plain(+file: String, verbose: Bool, stream: Bool) -> Go:
  match stream:
    case True{}:
      Go{QSize{path_in(file)}, SLSize{path_in(file)}}
    case False{}:
      Go{QRead{path_in(file)}, SXRead{False{}, False{}, verbose}}

def list_in(gz: Bool, +file: String, verbose: Bool) -> Go:
  match gz:
    case True{}:
      Go{QRead{path_in(file)}, SXRead{True{}, False{}, verbose}}
    case False{}:
      list_plain(file, verbose, Bool.not(String.eq(file, "-")))

def run_mode(create: Bool, extract: Bool, list: Bool, gz: Bool, verbose: Bool, +file: String, +level: U32, members: List<&2, String>) -> Go:
  match create, extract, list:
    case True{}, k1, k2:
      create_start(members, gz, verbose, path_out(file), level)
    case False{}, True{}, k2:
      Go{QRead{path_in(file)}, SXRead{gz, True{}, verbose}}
    case False{}, False{}, True{}:
      list_in(gz, file, verbose)
    case False{}, False{}, False{}:
      usage()

def start_opts(o: Opts, members: List<&2, String>) -> Go:
  match o:
    case Opts{mode, gz, verbose, file, level}:
      +m = mode
      run_mode(U32.is_eq(m, 1), U32.is_eq(m, 2), U32.is_eq(m, 3), gz, verbose, file, level, members)

def start(p: Opts & List<&2, String>) -> Go:
  (o, members) = p
  start_opts(o, members)

# the command line after the program's name, else TAR_ARGS's words
def args_got(args: List<String>) -> Go:
  match args:
    case Con{prog, Con{h, t}}:
      start(parse(args_list(h <> t)))
    case _:
      Go{QEnv{"TAR_ARGS"}, SEnv{}}

def env_got(r: Result<&1, &1, U32 & String, String>) -> Go:
  match r:
    case Done{line}:
      start(parse(words(line)))
    case Fail{e}:
      usage()

# the first request
def boot() -> Go:
  Go{QArgs{}, SArgs{}}

# a bound on a run's requests, for the loops that drive the machine: a
# run at depth d makes at most 2^d of them, so depth() allows 2^32
def depth() -> Nat:
  32n

# The step
# --------

def step(st: St, ans: Ans) -> Go:
  match st, ans:
    case SArgs{}, AArgs{args}:
      args_got(args)
    case SEnv{}, AEnv{r}:
      env_got(r)
    case SThreads{names, gz, verbose, out, level}, ANum{n}:
      create_cfg(names, gz, verbose, out, level, n)
    case SMan{name, rest, acc, +cfg}, ANum{size}:
      man_got(cfg_verbose(cfg), name, size, rest, acc, cfg)
    case SManSay{rest, acc, cfg}, AGo{}:
      man_next(rest, acc, cfg)
    case SCreated{members, +cfg}, AArr{a}:
      begin_body(cfg_gz(cfg), members, cfg)
    case SHead{members, cfg}, AArr{a}:
      first_batch(members, cfg)
    case SFillW{fuel, more, src, cap, pos, +dict, crc, total, +cfg}, AArr{a}:
      fill_next(fill_go(fuel, more, src, Words.Sink{a, cap, pos}, (dict + cfg_payload(cfg) : U32)), dict, crc, total, cfg)
    case SPlainW{src, done, cfg}, AArr{a}:
      plain_next(done, src, cfg)
    case SParts{parts, k, cfg}, AArr{a}:
      parts_next(parts, k, cfg)
    case SXRead{gz, extract, verbose}, AData{r}:
      walk_in(r, gz, extract, verbose)
    case SWalk{fuel, a, off, size, +n, extract, verbose}, AGo{}:
      walk_next(fuel, Ustar.header_at(a, next_off(off, size), n), n, extract, verbose)
    case SXSay{fuel, a, name, +off, +size, n, extract, verbose}, AGo{}:
      Go{QPut{name, a, (off + 512 : U32), size}, SXPut{fuel, off, size, n, extract, verbose}}
    case SXPut{fuel, off, size, +n, extract, verbose}, AArr{a}:
      walk_next(fuel, Ustar.header_at(a, next_off(off, size), n), n, extract, verbose)
    case SLSize{path}, ANum{n}:
      ls_start(path, n)
    case SLFirst{path, n, got}, AArr{a}:
      ls_first(Gzip.is_gzip(a), path, n, got)
    case SLNext{fuel, off, path, n}, AGo{}:
      ls_fill(fuel, off, path, n)
    case SLHdr{fuel, off, path, n, got}, AArr{a}:
      ls_next(fuel, Ustar.header_at(a, 0, got), off, path, n)
    case SEnd{}, x:
      finish()
    case s, x:
      Go{QDie{"tar: internal: an answer the machine did not ask for"}, SEnd{}}

# A pure world
# ------------
# The same step against files given as (name, bytes): a size is the
# length, a fill writes the bytes into the array, an append collects the
# output. run_create is tar c (or cz) of names; run_extract is tar x of an
# archive's bytes, answering the files it writes, in order.

type Wf is Data:
  Wf{name: String, bytes: List<&2, U32>}

def lsel(c: Bool, x: List<&2, U32>, y: List<&2, U32>) -> List<&2, U32>:
  match c:
    case True{}:
      x
    case False{}:
      y

# the bytes of the first file named name ([] for none)
def look(ws: List<&2, Wf>, +name: String) -> List<&2, U32>:
  match ws:
    case Nil{}:
      []
    case Con{Wf{n, b}, t}:
      lsel(String.eq(n, name), b, look(t, name))

def llen(xs: List<&2, U32>, +acc: U32) -> U32:
  match xs:
    case Nil{}:
      acc
    case Con{h, t}:
      llen(t, (acc + 1 : U32))

# the byte at j set to b, in a's packed words
def wb_set(r: Array<U32> & U32, +q: U32, +sh: U32, +b: U32) -> Array<U32>:
  (a, w) = r
  Array.set(U32, a, q, ((w .&. (U32.shln(255, U32.to_nat(sh)) .^. 4294967295)) .|. U32.shln((b .&. 255 : U32), U32.to_nat(sh)) : U32))

# the bytes xs into a from byte j
def wb_go(xs: List<&2, U32>, a: Array<U32>, +j: U32) -> Array<U32>:
  match xs:
    case Nil{}:
      a
    case Con{h, t}:
      wb_go(t, wb_set(Array.get(U32, a, (j >> 2n : U32)), (j >> 2n : U32), ((j .&. 3) << 3n : U32), h), (j + 1 : U32))

# n bytes of a from byte j, reversed onto out
type Rb is Type:
  Rb{a: Array<U32>, out: List<&2, U32>}

def rb_cons(r: Array<U32> & U32, out: List<&2, U32>) -> Rb:
  (a, b) = r
  Rb{a, b <> out}

def rb_go(n: Nat, st: Rb, +j: U32) -> Rb:
  match n, st:
    case 0n, r:
      r
    case 1n+p, Rb{a, out}:
      rb_go(p, rb_cons(Words.byte_at(a, j), out), (j + 1 : U32))

# an answer, the output so far (reversed), and whether the run is over
type Wr is Type:
  Wr{ans: Ans, out: List<&2, U32>, stop: Bool}

type Wt is Type:
  Wt{st: St, r: Wr}

def wr_app(r: Rb) -> Wr:
  match r:
    case Rb{a, o}:
      Wr{AArr{a}, o, False{}}

def wc_answer(q: Req, out: List<&2, U32>, +world: List<&2, Wf>, +threads: U32) -> Wr:
  match q:
    case QThreads{}:
      Wr{ANum{threads}, out, False{}}
    case QSize{name}:
      Wr{ANum{llen(look(world, name), 0)}, out, False{}}
    case QFill{name, off, a, start, n}:
      Wr{AArr{wb_go(List.take(&2, U32, List.drop(&2, U32, look(world, name), U32.to_nat(off)), U32.to_nat(n)), a, start)}, out, False{}}
    case QAppend{name, a, start, n}:
      wr_app(rb_go(U32.to_nat(n), Rb{a, out}, start))
    case QPut{name, a, start, n}:
      Wr{AArr{a}, out, False{}}
    case QSay{line}:
      Wr{AGo{}, out, False{}}
    case QPrint{line}:
      Wr{AGo{}, out, False{}}
    case _:
      Wr{AGo{}, out, True{}}

def wc_turn(g: Go, out: List<&2, U32>, +world: List<&2, Wf>, +threads: U32) -> Wt:
  match g:
    case Go{q, st}:
      Wt{st, wc_answer(q, out, world, threads)}

# 2^d steps (one at d = 0), or fewer if the run stops first
def wc_run(+d: Nat, t: Wt, +world: List<&2, Wf>, +threads: U32) -> Wt:
  match d, t:
    case 0n, Wt{st, Wr{ans, out, True{}}}:
      Wt{st, Wr{ans, out, True{}}}
    case 0n, Wt{st, Wr{ans, out, False{}}}:
      wc_turn(step(st, ans), out, world, threads)
    case 1n+p, Wt{st, Wr{ans, out, True{}}}:
      Wt{st, Wr{ans, out, True{}}}
    case 1n+(+p), Wt{st, Wr{ans, out, False{}}}:
      wc_run(p, wc_run(p, Wt{st, Wr{ans, out, False{}}}, world, threads), world, threads)

# the archive written so far
def wc_out(t: Wt) -> List<&2, U32>:
  match t:
    case Wt{st, Wr{ans, out, stop}}:
      List.reverse(&2, U32, out)

# the run one step at a time, for at most fuel steps
def wc_go(fuel: Nat, t: Wt, +world: List<&2, Wf>, +threads: U32) -> List<&2, U32>:
  match fuel, t:
    case 0n, Wt{st, Wr{ans, out, stop}}:
      List.reverse(&2, U32, out)
    case 1n+p, Wt{st, Wr{ans, out, True{}}}:
      List.reverse(&2, U32, out)
    case 1n+p, Wt{st, Wr{ans, out, False{}}}:
      wc_go(p, wc_turn(step(st, ans), out, world, threads), world, threads)

# tar c (gz: tar cz at level) of the named files of world, with threads
# workers (the batch size follows it), as the archive's bytes
def run_create(+world: List<&2, Wf>, names: List<&2, String>, gz: Bool, +level: U32, +threads: U32) -> List<&2, U32>:
  wc_out(wc_run(depth(), wc_turn(create_start(names, gz, False{}, "out", level), [], world, threads), world, threads))

# an answer, the files written so far (reversed), and whether the run is over
type Xr is Type:
  Xr{ans: Ans, files: List<&2, Wf>, stop: Bool}

type Xt is Type:
  Xt{st: St, r: Xr}

def xr_put(+name: String, r: Rb, files: List<&2, Wf>) -> Xr:
  match r:
    case Rb{a, o}:
      Xr{AArr{a}, Wf{name, List.reverse(&2, U32, o)} <> files, False{}}

def xr_answer(q: Req, files: List<&2, Wf>) -> Xr:
  match q:
    case QPut{name, a, start, n}:
      xr_put(name, rb_go(U32.to_nat(n), Rb{a, []}, start), files)
    case QSay{line}:
      Xr{AGo{}, files, False{}}
    case QPrint{line}:
      Xr{AGo{}, files, False{}}
    case _:
      Xr{AGo{}, files, True{}}

def xt_turn(g: Go, files: List<&2, Wf>) -> Xt:
  match g:
    case Go{q, st}:
      Xt{st, xr_answer(q, files)}

# 2^d steps (one at d = 0), or fewer if the run stops first
def xt_run(+d: Nat, t: Xt) -> Xt:
  match d, t:
    case 0n, Xt{st, Xr{ans, files, True{}}}:
      Xt{st, Xr{ans, files, True{}}}
    case 0n, Xt{st, Xr{ans, files, False{}}}:
      xt_turn(step(st, ans), files)
    case 1n+p, Xt{st, Xr{ans, files, True{}}}:
      Xt{st, Xr{ans, files, True{}}}
    case 1n+(+p), Xt{st, Xr{ans, files, False{}}}:
      xt_run(p, xt_run(p, Xt{st, Xr{ans, files, False{}}}))

# the files written so far, in order
def xt_out(t: Xt) -> List<&2, Wf>:
  match t:
    case Xt{st, Xr{ans, files, stop}}:
      List.reverse(&2, Wf, files)

# the run one step at a time, for at most fuel steps
def xt_go(fuel: Nat, t: Xt) -> List<&2, Wf>:
  match fuel, t:
    case 0n, Xt{st, Xr{ans, files, stop}}:
      List.reverse(&2, Wf, files)
    case 1n+p, Xt{st, Xr{ans, files, True{}}}:
      List.reverse(&2, Wf, files)
    case 1n+p, Xt{st, Xr{ans, files, False{}}}:
      xt_go(p, xt_turn(step(st, ans), files))

# tar x (gz: tar xz; gzip'd input is detected either way) of an archive's
# bytes: the files it writes, in order, as (name, bytes)
def run_extract(+bytes: List<&2, U32>, gz: Bool) -> List<&2, Wf>:
  +n = llen(bytes, 0)
  xt_out(xt_run(depth(), xt_turn(step(SXRead{gz, True{}, False{}}, AData{(wb_go(bytes, Array.new(U32, Words.depth_for(((n >> 2n) + 4 : U32)), 0), 0), n)}), [])))
