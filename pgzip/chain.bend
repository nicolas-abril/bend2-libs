# The parallel gzip decoder (PAR-PLAN.md 1.5): gzip-frame's one-pass reader
# (reader.bend: headers, trailers, CRC and counts, the statuses) over the
# whole input, with two more moves in a member's data: decode to a stop
# (seg_mem, seg.bend's segments) and take over a region decoded
# speculatively (accept, acc.bend). Regions are decoded in parallel (spec),
# each from the key its finder guessed, after the marker planes; the chain
# uses one only when its own position is that key, so a wrong guess costs
# time and nothing else: the reader decodes on sequentially.
# NOT PROVED: only the reader's step is (proof/chstep2.bend); PAR-PLAN.md 3,
# C lists what is missing. Nothing may use it as a proved decoder.
import Base
import ../byte-words/words.bend as Words
import ../deflate/deflate.bend as D
import ../deflate/window.bend as W
import ../gzip-frame/reader.bend as Rr
import ./seg.bend as SG
import ./pair.bend as P2
import ./acc.bend as Ac
import ./chk.bend as CK
import ./find.bend as F
import ./resw.bend as Rw

# the history's bytes
def hist() -> U32:
  32768

# Speculative regions
# -------------------

# a region: a view a of the input (n bytes from byte inb), the bits of the
# view [from, stop) its first block starts in
type Rg is Type:
  Rg{a: Array<U32>, n: U32, inb: U32, from: U32, stop: U32}

# a region decoded from bit key of the input after the marker planes (the
# view's first byte is the input's inb), or none
type Sx is Type:
  SNone{}
  SGot{x: P2.Wz2, inb: U32, key: U32}

# the key used: none() is past any region, as is a bad guess
def spec_go(ok: Bool, a: Array<U32>, +k: U32, +n: U32, +inb: U32, +stop: U32, +lim: U32, +e: Nat) -> Sx:
  match ok:
    case True{}:
      SGot{Ac.acc_seg(Rr.fuel(n, lim), a, (k >> 3n : U32), (k .&. 7 : U32), n, Ac.ph_arr(Ac.ph1(U32.to_nat(hist()), 0), e), Ac.ph_arr(Ac.ph2(U32.to_nat(hist()), 0), e), hist(), lim, False{}, stop), inb, ((inb << 3n) + k : U32)}
    case False{}:
      SNone{}

def spec_at(f: F.Fd, a: Array<U32>, +n: U32, +inb: U32, +stop: U32, +lim: U32, +e: Nat) -> Sx:
  match f:
    case F.Fd{x, +key}:
      spec_go(U32.is_lt((key >> 3n : U32), n), a, key, n, inb, stop, lim, e)

# the finder reads a copy, so that nothing has to be proved of it
def spec_cl(r: Array<U32> & Array<U32>, +n: U32, +inb: U32, +from: U32, +stop: U32, +lim: U32, +e: Nat) -> Sx:
  (a, b) = r
  spec_at(F.find(b, from, stop, n), a, n, inb, stop, lim, e)

# Exported: a region's work
def spec(r: Rg, +lim: U32, +e: Nat) -> Sx:
  match r:
    case Rg{a, n, inb, from, stop}:
      spec_cl(Array.clone(U32, a), n, inb, from, stop, lim, e)

# the parallel map: regions in a balanced tree, a fork at every node
type Rt is Type:
  RLeaf{r: Rg}
  RNode{l: Rt, r: Rt}

type St is Type:
  SLeaf{s: Sx}
  SNode{l: St, r: St}

def specs(t: Rt, +lim: U32, +e: Nat) -> St:
  match t:
    case RLeaf{r}:
      SLeaf{spec(r, lim, e)}
    case RNode{l, r}:
      a b = specs(l, lim, e) specs(r, lim, e)
      SNode{a, b}

def st_list(t: St, acc: List<&1, Sx>) -> List<&1, Sx>:
  match t:
    case SLeaf{s}:
      Con{s, acc}
    case SNode{l, r}:
      st_list(l, st_list(r, acc))

# The chain's state
# -----------------

# n bytes of a from byte start, to be put out
type Oc is Type:
  Oc{a: Array<U32>, start: U32, n: U32}

# the reader, the output window's bytes already put out, and the bytes to
# put out (latest first)
type Ch is Type:
  Ch{rd: Rr.Rd, em: U32, out: List<&1, Oc>}

# The output window cut down to its last 32 KiB, in a fresh array of 2^e
# words; its bytes put out
# ----------------------------------------------------------------------

def lw_put(r: Array<U32> & U32, dst: Array<U32>, +i: U32) -> W.Cw:
  (src, v) = r
  W.Cw{src, Array.set(U32, dst, i, v)}

# n words from byte s of src to words i, i + 1, ... of dst
def lw_loop(n: Nat, st: W.Cw, +s: U32, +i: U32) -> W.Cw:
  match n, st:
    case 0n, r:
      r
    case 1n+p, W.Cw{src, dst}:
      lw_loop(p, lw_put(Words.le32_at(src, s), dst, i), (s + 4 : U32), (i + 1 : U32))

def rb_fin(c: W.Cw, br: D.Br, +pos: U32, ph: W.Ph, last: Bool, +crc: U32, +cnt: U32, +total: U32, at: Rr.At, eof: Bool, st: Rr.Rs, +em: U32, out: List<&1, Oc>) -> Ch:
  match c:
    case W.Cw{src, dst}:
      Ch{Rr.Rd{W.Wz{br, dst, hist(), ph, last}, crc, cnt, total, hist(), at, eof, st}, hist(), Con{Oc{src, em, (pos - em : U32)}, out}}

def rb_go(big: Bool, br: D.Br, o: Array<U32>, +pos: U32, ph: W.Ph, last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, at: Rr.At, eof: Bool, st: Rr.Rs, +em: U32, out: List<&1, Oc>, +e: Nat) -> Ch:
  match big:
    case True{}:
      rb_fin(lw_loop(U32.to_nat(8192), W.Cw{o, Array.new(U32, e, 0)}, (pos - hist() : U32), 0), br, pos, ph, last, crc, cnt, total, at, eof, st, em, out)
    case False{}:
      Ch{Rr.Rd{W.Wz{br, o, pos, ph, last}, crc, cnt, total, from, at, eof, st}, em, out}

# Exported: the cut (when the window holds more than 32 KiB, all CRC'd)
def rebase(c: Ch, +e: Nat) -> Ch:
  match c:
    case Ch{rd, em, out}:
      match rd:
        case Rr.Rd{z, crc, cnt, total, +from, at, eof, st}:
          match z:
            case W.Wz{br, o, +pos, ph, last}:
              rb_go(U32.is_lt(hist(), pos) && U32.is_eq(from, pos), br, o, pos, ph, last, crc, cnt, total, from, at, eof, st, em, out, e)

# Decoding on to a stop
# ---------------------

# a stop for room (or at a stop bit) made live again: the chain makes the
# room itself (rebase), so its reader is always live, done or damaged
def lv(st: Rr.Rs, z: W.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, at: Rr.At, +eof: Bool) -> Rr.Rd:
  match st:
    case Rr.RFull{}:
      Rr.Rd{W.resume(z), crc, cnt, total, from, at, eof, Rr.RGo{}}
    case r:
      Rr.Rd{z, crc, cnt, total, from, at, eof, r}

def alive(r: Rr.Rd) -> Rr.Rd:
  match r:
    case Rr.Rd{z, crc, cnt, total, from, at, eof, st}:
      lv(st, z, crc, cnt, total, from, at, eof)

# reader.bend's st_mem with seg.bend's run: to the first block boundary at
# or past bit stop of the input
def seg_mem(z: W.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, +lim: U32, +eof: Bool, +stop: U32, +seen: U32) -> Rr.Rd:
  match z:
    case W.Wz{br, out, pos, ph, last}:
      match br:
        case D.Br{a, bp, n, buf, bc}:
          +nn = n
          alive(Rr.mem_new(SG.seg(Rr.fuel(nn, lim), W.Wz{D.Br{a, bp, nn, buf, bc}, out, pos, ph, last}, lim, eof, stop, Rr.mem_floor(from, seen)), crc, cnt, total, from, eof, seen))

# one step of the reader, a member's data decoded to the stop
def stepj(at: Rr.At, z: W.Wz, +crc: U32, +cnt: U32, +total: U32, +from: U32, +lim: U32, +eof: Bool, +stop: U32) -> Rr.Rd:
  match at:
    case Rr.AMem{seen}:
      seg_mem(z, crc, cnt, total, from, lim, eof, stop, seen)
    case Rr.ATrl{}:
      Rr.st_trl(z, crc, cnt, total, eof)
    case Rr.AHdr{}:
      Rr.st_hdr(z, total, eof, Rr.AHdr{}, Rr.RDone{})
    case Rr.AFirst{}:
      Rr.st_hdr(z, total, eof, Rr.AFirst{}, Rr.RBadData{})
    case Rr.AScan{flg, hp}:
      Rr.st_scan(z, flg, hp, crc, cnt, total, eof)

# the reader's byte position as a bit position, and whether it stands at a
# block boundary in a member's data with a block to come
def in_mem(+at: Bool, ph: W.Ph) -> W.Ph & Bool:
  match ph:
    case W.PFull{q}:
      match q:
        case W.PHead{}:
          (W.PFull{W.PHead{}}, at)
        case r:
          (W.PFull{r}, False{})
    case W.PHead{}:
      (W.PHead{}, at)
    case r:
      (r, False{})

def is_mem(at: Rr.At) -> Rr.At & Bool:
  match at:
    case Rr.AMem{seen}:
      (Rr.AMem{seen}, True{})
    case r:
      (r, False{})

# whether the status lets the reader go on
def live(st: Rr.Rs) -> Rr.Rs & Bool:
  match st:
    case Rr.RGo{}:
      (Rr.RGo{}, True{})
    case r:
      (r, False{})

# where the chain stands: at a block boundary (at) at bit q, and whether
# its reader goes on
type Pp is Type:
  Pp{c: Ch, q: U32, at: Bool, go: Bool}

def pp3(s: Rr.Rs & Bool, a: Rr.At, p: W.Ph & Bool, br: D.Br, o: Array<U32>, +pos: U32, +last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, eof: Bool, +em: U32, out: List<&1, Oc>) -> Pp:
  (st, go) = s
  (ph, hd) = p
  match br:
    case D.Br{i, +bp, n, buf, +bc}:
      Pp{Ch{Rr.Rd{W.Wz{D.Br{i, bp, n, buf, bc}, o, pos, ph, last}, crc, cnt, total, from, a, eof, st}, em, out}, ((bp << 3n) - bc : U32), hd && Bool.not(last), go}

def pp2(a: Rr.At & Bool, s: Rr.Rs & Bool, ph: W.Ph, br: D.Br, o: Array<U32>, +pos: U32, +last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, eof: Bool, +em: U32, out: List<&1, Oc>) -> Pp:
  (at, m) = a
  pp3(s, at, in_mem(m, ph), br, o, pos, last, crc, cnt, total, from, eof, em, out)

def place(c: Ch) -> Pp:
  match c:
    case Ch{rd, em, out}:
      match rd:
        case Rr.Rd{z, crc, cnt, total, from, at, eof, st}:
          match z:
            case W.Wz{br, o, pos, ph, last}:
              pp2(is_mem(at), live(st), ph, br, o, pos, last, crc, cnt, total, from, eof, em, out)

# the reader on, one step
def on(c: Ch, +lim: U32, +stop: U32) -> Ch:
  match c:
    case Ch{rd, em, out}:
      match rd:
        case Rr.Rd{z, crc, cnt, total, from, at, eof, st}:
          Ch{stepj(at, z, crc, cnt, total, from, lim, eof, stop), em, out}

# done: the chain is at a boundary at or past bit stop, or its reader ended
type Av is Type:
  Av{c: Ch, q: U32, at: Bool, go: Bool, done: Bool}

def adv_go(p: Pp, +stop: U32) -> Av:
  match p:
    case Pp{c, +q, +at, +go}:
      Av{c, q, at, go, Bool.not(go) || at && U32.is_le(stop, q)}

# Exported: the chain on to the first block boundary at or past bit stop,
# or the reader's end (done or damaged), its window cut at every step
def adv(fuel: Nat, r: Av, +lim: U32, +e: Nat, +stop: U32) -> Pp:
  match fuel, r:
    case 0n, Av{c, q, at, go, done}:
      Pp{c, q, at, go}
    case 1n+f, Av{c, q, at, go, done}:
      match done:
        case True{}:
          Pp{c, q, at, go}
        case False{}:
          adv(f, adv_go(place(on(rebase(c, e), lim, stop)), stop), lim, e, stop)

# Accepting a region
# ------------------

# a phase short of the region's view is live again in the whole input: any
# stop becomes PFull (alive resumes it)
def ph_full(ph: W.Ph) -> W.Ph:
  match ph:
    case W.PFull{q}:
      W.PFull{q}
    case W.PIn{q}:
      W.PFull{q}
    case W.PEnd{}:
      W.PEnd{}
    case W.PHead{}:
      W.PFull{W.PHead{}}
    case W.PHuf{hs}:
      W.PFull{W.PHuf{hs}}
    case W.PSto{l}:
      W.PFull{W.PSto{l}}

# the region's reader moved to the whole input a (n bytes)
def to_main(br: D.Br, a: Array<U32>, +n: U32, +inb: U32) -> D.Br:
  match br:
    case D.Br{v, bp, vn, buf, cnt}:
      D.Br{a, (bp + inb : U32), n, buf, cnt}

# (a region's own copies are not checked against its member's start, so
# the member is taken as 32 KiB along: no later copy is checked either)
def acc_rd(y: W.Wz, a: Array<U32>, +n: U32, +inb: U32, +crc: U32, +cnt: U32, +total: U32, +eof: Bool) -> Rr.Rd:
  match y:
    case W.Wz{br, o, pos, ph, last}:
      alive(Rr.mem_new(W.Wz{to_main(br, a, n, inb), o, pos, ph_full(ph), last}, crc, cnt, total, hist(), eof, 32768))

# the chain at the region's key with y the region's accepted state (over
# its window): the reader goes on from y
def accept(c: Ch, y: W.Wz, +inb: U32) -> Ch:
  match c:
    case Ch{rd, em, out}:
      match rd:
        case Rr.Rd{z, crc, cnt, total, from, at, eof, st}:
          match z:
            case W.Wz{br, o, pos, ph, last}:
              match br:
                case D.Br{a, bp, n, buf, bc}:
                  Ch{acc_rd(y, a, n, inb, crc, cnt, total, eof), em, out}

def win_put(k: W.Cw, br: D.Br, +pos: U32, ph: W.Ph, last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, at: Rr.At, eof: Bool, st: Rr.Rs, +em: U32, out: List<&1, Oc>) -> Ch & Array<U32>:
  match k:
    case W.Cw{src, dst}:
      (Ch{Rr.Rd{W.Wz{br, src, pos, ph, last}, crc, cnt, total, from, at, eof, st}, em, out}, dst)

# the chain's window array, copied out (its first 2^13 words hold the last
# 32 KiB after rebase)
def win_copy(c: Ch) -> Ch & Array<U32>:
  match c:
    case Ch{rd, em, out}:
      match rd:
        case Rr.Rd{z, crc, cnt, total, from, at, eof, st}:
          match z:
            case W.Wz{br, o, pos, ph, last}:
              win_put(lw_loop(U32.to_nat(8192), W.Cw{o, Array.new(U32, 13n, 0)}, 0, 0), br, pos, ph, last, crc, cnt, total, from, at, eof, st, em, out)

# rd_check on the chain's reader, and the window exactly 32 KiB
def ok_rd(r: D.Br & Bool, o: Array<U32>, +pos: U32, ph: W.Ph, last: Bool, +crc: U32, +cnt: U32, +total: U32, +from: U32, at: Rr.At, eof: Bool, st: Rr.Rs, +em: U32, out: List<&1, Oc>) -> Ch & Bool:
  (br, ok) = r
  (Ch{Rr.Rd{W.Wz{br, o, pos, ph, last}, crc, cnt, total, from, at, eof, st}, em, out}, ok && U32.is_eq(pos, hist()))

def ready(c: Ch) -> Ch & Bool:
  match c:
    case Ch{rd, em, out}:
      match rd:
        case Rr.Rd{z, crc, cnt, total, from, at, eof, st}:
          match z:
            case W.Wz{br, o, +pos, ph, last}:
              ok_rd(CK.rd_check(br), o, pos, ph, last, crc, cnt, total, from, at, eof, st, em, out)

# Resolving regions in parallel
# -----------------------------
# Regions that follow one another (each starts where the one before
# stopped) are resolved together: the window of each is guessed from the
# one before (resw.bend's tl_loop), then all are resolved in parallel, and
# the chain accepts each only if its true window is the one guessed.

# a region to resolve: its planes, its window w and a copy v of it
type Jb is Type:
  Jb{x: P2.Wz2, w: Array<U32>, v: Array<U32>, inb: U32, key: U32}

# a region resolved through the window v
type Jr is Type:
  Jr{y: W.Wz, v: Array<U32>, inb: U32, key: U32}

type Jt is Type:
  JNil{}
  JOne{j: Jb}
  JNode{l: Jt, r: Jt}

type Ju is Type:
  UNil{}
  UOne{j: Jr}
  UNode{l: Ju, r: Ju}

def res1(j: Jb, +e: Nat) -> Jr:
  match j:
    case Jb{x, w, v, inb, key}:
      Jr{Rw.res_w(x, w, e), v, inb, key}

def res_tree(t: Jt, +e: Nat) -> Ju:
  match t:
    case JNil{}:
      UNil{}
    case JOne{j}:
      UOne{res1(j, e)}
    case JNode{l, r}:
      a b = res_tree(l, e) res_tree(r, e)
      UNode{a, b}

def ju_list(t: Ju, acc: List<&1, Jr>) -> List<&1, Jr>:
  match t:
    case UNil{}:
      acc
    case UOne{j}:
      Con{j, acc}
    case UNode{l, r}:
      ju_list(l, ju_list(r, acc))

# one level of the tree: neighbours joined
def jt_pairs(ts: List<&1, Jt>) -> List<&1, Jt>:
  match ts:
    case Nil{}:
      []
    case Con{a, Nil{}}:
      [a]
    case Con{a, Con{b, t}}:
      Con{JNode{a, b}, jt_pairs(t)}

# the tree of the trees ts in order, once n levels have joined them all
def jt_tree(n: Nat, ts: List<&1, Jt>) -> Jt:
  match n, ts:
    case k, Nil{}:
      JNil{}
    case 0n, Con{a, t}:
      a
    case 1n+p, Con{a, t}:
      jt_tree(p, jt_pairs(Con{a, t}))

# a region's end: where its reader stands, and whether at a boundary
type En is Type:
  En{x: P2.Wz2, q: U32, hd: Bool}

def en_hd(p: W.Ph & Bool, br: D.Br, o1: Array<U32>, o2: Array<U32>, +pos: U32, +last: Bool, +inb: U32) -> En:
  (ph, hd) = p
  match br:
    case D.Br{a, +bp, n, buf, +cnt}:
      En{P2.Wz2{D.Br{a, bp, n, buf, cnt}, o1, o2, pos, ph, last}, (((bp + inb) << 3n) - cnt : U32), hd && Bool.not(last)}

def en(x: P2.Wz2, +inb: U32) -> En:
  match x:
    case P2.Wz2{br, o1, o2, pos, ph, last}:
      en_hd(in_mem(True{}, ph), br, o1, o2, pos, last, inb)

# the window after the region
type Nw is Type:
  Nw{x: P2.Wz2, w: Array<U32>, w2: Array<U32>}

def nw_of(t: Rw.Tl, br: D.Br, +pos: U32, ph: W.Ph, last: Bool) -> Nw:
  match t:
    case Rw.Tl{o1, o2, w, out}:
      Nw{P2.Wz2{br, o1, o2, pos, ph, last}, w, out}

def nw(x: P2.Wz2, w: Array<U32>) -> Nw:
  match x:
    case P2.Wz2{br, o1, o2, +pos, ph, last}:
      nw_of(Rw.tl_loop(U32.to_nat(8192), Rw.Tl{o1, o2, w, Array.new(U32, 13n, 0)}, (pos - hist() : U32), 0), br, pos, ph, last)

# the jobs so far (latest first), the next region's window and key, whether
# a region may still follow (hd), and the regions left (latest first)
type Ja is Type:
  Ja{js: List<&1, Jt>, w: Array<U32>, key: U32, hd: Bool, rest: List<&1, Sx>}

def ja_nw(v: Array<U32> & Array<U32>, x: P2.Wz2, w2: Array<U32>, js: List<&1, Jt>, +inb: U32, +key: U32, +q: U32, +hd: Bool, rest: List<&1, Sx>) -> Ja:
  (w, u) = v
  Ja{Con{JOne{Jb{x, w, u, inb, key}}, js}, w2, q, hd, rest}

def ja_w(n: Nw, js: List<&1, Jt>, +inb: U32, +key: U32, +q: U32, +hd: Bool, rest: List<&1, Sx>) -> Ja:
  match n:
    case Nw{x, w, w2}:
      ja_nw(Array.clone(U32, w), x, w2, js, inb, key, q, hd, rest)

def ja_en(n: En, w: Array<U32>, js: List<&1, Jt>, +inb: U32, +key: U32, rest: List<&1, Sx>) -> Ja:
  match n:
    case En{x, q, hd}:
      ja_w(nw(x, w), js, inb, key, q, hd, rest)

def ja_got(hit: Bool, x: P2.Wz2, +inb: U32, +k: U32, js: List<&1, Jt>, w: Array<U32>, +key: U32, rest: List<&1, Sx>) -> Ja:
  match hit:
    case True{}:
      ja_en(en(x, inb), w, js, inb, k, rest)
    case False{}:
      Ja{js, w, key, False{}, Con{SGot{x, inb, k}, rest}}

def ja_step(s: Sx, a: Ja) -> Ja:
  match s, a:
    case SNone{}, r:
      r
    case SGot{x, inb, +k}, Ja{js, w, +key, hd, rest}:
      ja_got(hd && U32.is_eq(k, key), x, inb, k, js, w, key, rest)

def ja_loop(xs: List<&1, Sx>, a: Ja) -> Ja:
  match xs:
    case Nil{}:
      a
    case Con{s, t}:
      ja_loop(t, ja_step(s, a))

# Accepting the resolved regions
# ------------------------------

# whether the first n words of a and b are the same
type Eq is Type:
  Eq{a: Array<U32>, b: Array<U32>, ok: Bool}

def eq_b(r: Array<U32> & U32, a: Array<U32>, +x: U32, ok: Bool) -> Eq:
  (b, y) = r
  Eq{a, b, ok && U32.is_eq(x, y)}

def eq_a(r: Array<U32> & U32, b: Array<U32>, +i: U32, ok: Bool) -> Eq:
  (a, x) = r
  eq_b(Array.get(U32, b, i), a, x, ok)

def eq_loop(n: Nat, e: Eq, +i: U32) -> Eq:
  match n, e:
    case 0n, r:
      r
    case 1n+p, Eq{a, b, ok}:
      eq_loop(p, eq_a(Array.get(U32, a, i), b, i, ok), (i + 1 : U32))

def ac_if(ok: Bool, c: Ch, y: W.Wz, +inb: U32) -> Ch:
  match ok:
    case True{}:
      accept(c, y, inb)
    case False{}:
      c

def ac_eq(e: Eq, c: Ch, y: W.Wz, +inb: U32) -> Ch:
  match e:
    case Eq{a, b, ok}:
      ac_if(ok, c, y, inb)

def ac_w(r: Ch & Array<U32>, y: W.Wz, v: Array<U32>, +inb: U32) -> Ch:
  (c, w) = r
  ac_eq(eq_loop(U32.to_nat(8192), Eq{w, v, True{}}, 0), c, y, inb)

def ac_rdy(r: Ch & Bool, y: W.Wz, v: Array<U32>, +inb: U32) -> Ch:
  (c, ok) = r
  match ok:
    case True{}:
      ac_w(win_copy(c), y, v, inb)
    case False{}:
      c

def ac_hit(hit: Bool, c: Ch, y: W.Wz, v: Array<U32>, +inb: U32, +e: Nat) -> Ch:
  match hit:
    case True{}:
      ac_rdy(ready(rebase(c, e)), y, v, inb)
    case False{}:
      c

def ac_at(p: Pp, y: W.Wz, v: Array<U32>, +inb: U32, +key: U32, +e: Nat) -> Ch:
  match p:
    case Pp{c, q, at, go}:
      ac_hit(go && at && U32.is_eq(q, key), c, y, v, inb, e)

# the resolved regions taken over in order, each where the chain stands at
# its key with its window
def ac_list(js: List<&1, Jr>, c: Ch, +e: Nat) -> Ch:
  match js:
    case Nil{}:
      c
    case Con{Jr{y, v, inb, key}, t}:
      ac_list(t, ac_at(place(c), y, v, inb, key, e), e)

# Exported: the chain past the regions xs: on to the first one's key (or
# past it), then the regions that follow one another resolved and taken
# over, then the rest
type Cr is Type:
  Cr{c: Ch, rest: List<&1, Sx>}

def ch_res(a: Ja, c: Ch, +e: Nat) -> Cr:
  match a:
    case Ja{js, w, key, hd, rest}:
      Cr{ac_list(ju_list(res_tree(jt_tree(5n, List.reverse(&1, Jt, js)), e), []), c, e), List.reverse(&1, Sx, rest)}

def ch_win(r: Ch & Array<U32>, xs: List<&1, Sx>, +key: U32, +e: Nat) -> Cr:
  (c, w) = r
  ch_res(ja_loop(xs, Ja{[], w, key, True{}, []}), c, e)

# the window must be 32 KiB (ready): else the first region is the chain's
def ch_full(r: Ch & Bool, xs: List<&1, Sx>, +key: U32, +e: Nat) -> Cr:
  (c, ok) = r
  match ok, xs:
    case True{}, r:
      ch_win(win_copy(c), r, key, e)
    case False{}, Nil{}:
      Cr{c, []}
    case False{}, Con{s, t}:
      Cr{c, t}

def ch_hit(hit: Bool, c: Ch, xs: List<&1, Sx>, +key: U32, +e: Nat) -> Cr:
  match hit, xs:
    case True{}, r:
      ch_full(ready(rebase(c, e)), r, key, e)
    case False{}, Nil{}:
      Cr{c, []}
    case False{}, Con{s, t}:
      Cr{c, t}

def ch_at(p: Pp, xs: List<&1, Sx>, +key: U32, +e: Nat) -> Cr:
  match p:
    case Pp{c, q, at, go}:
      ch_hit(go && at && U32.is_eq(q, key), c, xs, key, e)

# one round: the regions before the first with a key dropped
def ch_round(c: Cr, +fuel: Nat, +lim: U32, +e: Nat) -> Cr:
  match c:
    case Cr{c, Nil{}}:
      Cr{c, []}
    case Cr{c, Con{SNone{}, t}}:
      Cr{c, t}
    case Cr{c, Con{SGot{x, inb, +key}, t}}:
      ch_at(adv(fuel, adv_go(place(c), key), lim, e, key), Con{SGot{x, inb, key}, t}, key, e)

# n rounds: each takes at least one region
def ch_rounds(n: Nat, c: Cr, +fuel: Nat, +lim: U32, +e: Nat) -> Cr:
  match n:
    case 0n:
      c
    case 1n+p:
      ch_rounds(p, ch_round(c, fuel, lim, e), fuel, lim, e)

def cr_ch(c: Cr) -> Ch:
  match c:
    case Cr{c, rest}:
      c

def chain(n: Nat, +fuel: Nat, xs: List<&1, Sx>, c: Ch, +lim: U32, +e: Nat) -> Ch:
  cr_ch(ch_rounds(n, Cr{c, xs}, fuel, lim, e))

# The start: the whole input in a, n bytes
def start(a: Array<U32>, +n: U32, +e: Nat) -> Ch:
  Ch{Rr.start(a, n, True{}, e), 0, []}
