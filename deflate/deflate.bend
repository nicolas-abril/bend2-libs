# gralha-deflate: RFC 1951 DEFLATE over gralha-byte-words packed arrays.
# inflate decodes a raw stream into an exactly sized output; compress
# encodes with LZ77 and dynamic Huffman blocks (levels 1-9, 0 stores),
# splitting the input into 248 KiB chunks that compress in parallel and
# concatenate into one stream. write_parts writes the chunks in order.
import Base
import ../byte-words/words.bend as Words

def pick(c: Bool, a: U32, b: U32) -> U32:
  match c:
    case True{}:
      a
    case False{}:
      b
def b2u(b: Bool) -> U32:
  match b:
    case False{}:
      0
    case True{}:
      1

# Bit reader
# ----------
# bits come least significant first out of each byte of the words from
# pos; past n the stream reads as zeros

type Br is Type:
  Br{a: Array<U32>, pos: U32, n: U32, buf: U32, cnt: U32}

# the refill: need says the buffer is still short of kk bits
type Bf is Type:
  Bf{a: Array<U32>, pos: U32, n: U32, buf: U32, cnt: U32, need: Bool}

def bf_byte(r: Array<U32> & U32, +pos: U32, +n: U32, +buf: U32, +cnt: U32, +kk: U32) -> Bf:
  (a, b) = r
  +c2 = (cnt + 8 : U32)
  Bf{a, (pos + 1 : U32), n, (buf .|. U32.shln(b, U32.to_nat(cnt)) : U32), c2, U32.is_lt(c2, kk)}

def bf_step(a: Array<U32>, +pos: U32, +n: U32, +buf: U32, +cnt: U32, +kk: U32, live: Bool) -> Bf:
  match live:
    case True{}:
      bf_byte(Words.byte_at(a, pos), pos, n, buf, cnt, kk)
    case False{}:
      +c2 = (cnt + 8 : U32)
      Bf{a, (pos + 1 : U32), n, buf, c2, U32.is_lt(c2, kk)}

def bf_loop(fuel: Nat, st: Bf, +kk: U32) -> Bf:
  match fuel, st:
    case 0n, r:
      r
    case 1n+p, Bf{a, pos, n, buf, cnt, need}:
      match need:
        case False{}:
          Bf{a, pos, n, buf, cnt, False{}}
        case True{}:
          +pp = pos
          +nn = n
          bf_loop(p, bf_step(a, pp, nn, buf, cnt, kk, U32.is_lt(pp, nn)), kk)

def bf_br(st: Bf) -> Br:
  match st:
    case Bf{a, pos, n, buf, cnt, need}:
      Br{a, pos, n, buf, cnt}

# at least kk bits (kk <= 25): when fewer wait, whole bytes on to 25 bits,
# so most reads after it find their bits already in the buffer
def br_ready(br: Br, +kk: U32) -> Br:
  match br:
    case Br{a, pos, n, buf, cnt}:
      +c = cnt
      bf_br(bf_loop(4n, Bf{a, pos, n, buf, c, U32.is_lt(c, kk)}, 25))

def br_take(+k: Nat, +kk: U32, br: Br) -> Br & U32:
  match br:
    case Br{a, pos, n, buf, cnt}:
      +b = buf
      (Br{a, pos, n, U32.shrn(b, k), (cnt - kk : U32)}, (b .&. (U32.shln(1, k) - 1) : U32))

# k bits, k <= 16
def br_bits(+k: Nat, br: Br) -> Br & U32:
  +kk = U32.from_nat(k)
  br_take(k, kk, br_ready(br, kk))

# exactly the bytes kk bits need: the stored block's LEN and NLEN, after
# which its bytes are read from pos with nothing left in the buffer
def br_readyx(br: Br, +kk: U32) -> Br:
  match br:
    case Br{a, pos, n, buf, cnt}:
      +c = cnt
      bf_br(bf_loop(4n, Bf{a, pos, n, buf, c, U32.is_lt(c, kk)}, kk))

def br_bitsx(+k: Nat, br: Br) -> Br & U32:
  +kk = U32.from_nat(k)
  br_take(k, kk, br_readyx(br, kk))

# drop the bits of a partial byte
def br_align(br: Br) -> Br:
  match br:
    case Br{a, pos, n, buf, cnt}:
      +c = cnt
      Br{a, pos, n, U32.shrn(buf, U32.to_nat((c % 8 : U32))), (c - c % 8 : U32)}

# Huffman
# -------
# canonical codes as in zlib's puff: cnt[len] codes of each length,
# sym[] the symbols ordered by (length, value); a code is decoded from a
# peeked 15-bit window, walking the lengths

type Huf is Type:
  Huf{cnt: Array<U32>, sym: Array<U32>, fast: Array<U32>}

# count the lengths: cnt[len[i]] += 1
type Cs is Type:
  Cs{lens: Array<U32>, cnt: Array<U32>}

def cnt_set(lens: Array<U32>, +l: U32, rc: Array<U32> & U32) -> Cs:
  (cnt, c) = rc
  Cs{lens, Array.set(U32, cnt, l, (c + 1 : U32))}

def cnt_at(rl: Array<U32> & U32, cnt: Array<U32>) -> Cs:
  (lens, l) = rl
  +ll = l
  cnt_set(lens, ll, Array.get(U32, cnt, ll))

def cnt_loop(n: Nat, st: Cs, +i: U32) -> Cs:
  match n, st:
    case 0n, r:
      r
    case 1n+p, Cs{lens, cnt}:
      cnt_loop(p, cnt_at(Array.get(U32, lens, i), cnt), (i + 1 : U32))

# offsets: offs[l+1] = offs[l] + cnt[l], for l in 1..15
type Of is Type:
  Of{cnt: Array<U32>, offs: Array<U32>}

def offs_at(rc: Array<U32> & U32, offs: Array<U32>, +l: U32, +o: U32) -> Of & U32:
  (cnt, c) = rc
  +oc = (o + c : U32)
  (Of{cnt, Array.set(U32, offs, (l + 1 : U32), oc)}, oc)

def offs_loop(n: Nat, st: Of & U32, +l: U32) -> Of:
  match n, st:
    case 0n, (r, o):
      r
    case 1n+p, (Of{cnt, offs}, o):
      offs_loop(p, offs_at(Array.get(U32, cnt, l), offs, l, o), (l + 1 : U32))

# place: sym[offs[len[i]]] = i and offs[len[i]] += 1, for lengths > 0
type Pl is Type:
  Pl{lens: Array<U32>, offs: Array<U32>, sym: Array<U32>}

def place_skip(lens: Array<U32>, sym: Array<U32>, ro: Array<U32> & U32) -> Pl:
  (offs, o) = ro
  Pl{lens, offs, sym}

def place_do(lens: Array<U32>, +l: U32, +i: U32, sym: Array<U32>, ro: Array<U32> & U32) -> Pl:
  (offs, o) = ro
  +oo = o
  Pl{lens, Array.set(U32, offs, l, (oo + 1 : U32)), Array.set(U32, sym, oo, i)}

def place_put(lens: Array<U32>, +l: U32, +i: U32, sym: Array<U32>, ro: Array<U32> & U32, live: Bool) -> Pl:
  match live:
    case False{}:
      place_skip(lens, sym, ro)
    case True{}:
      place_do(lens, l, i, sym, ro)

def place_at(rl: Array<U32> & U32, offs: Array<U32>, sym: Array<U32>, +i: U32) -> Pl:
  (lens, l) = rl
  +ll = l
  place_put(lens, ll, i, sym, Array.get(U32, offs, ll), U32.is_ne(ll, 0))

def place_loop(n: Nat, st: Pl, +i: U32) -> Pl:
  match n, st:
    case 0n, r:
      r
    case 1n+p, Pl{lens, offs, sym}:
      place_loop(p, place_at(Array.get(U32, lens, i), offs, sym, i), (i + 1 : U32))

def len_base(+c: U32) -> U32:
  +e = ((c - 4) >> 2n : U32)
  pick(U32.is_lt(c, 8), (c + 3 : U32), pick(U32.is_eq(c, 28), 258, (3 + U32.shln(1, U32.to_nat((e + 2 : U32))) + U32.shln((c - (4 * e + 4) : U32), U32.to_nat(e)) : U32)))

def len_extra(+c: U32) -> U32:
  pick(U32.is_lt(c, 8) || U32.is_eq(c, 28), 0, ((c - 4) >> 2n : U32))

def dist_base(+c: U32) -> U32:
  +e = ((c - 2) >> 1n : U32)
  pick(U32.is_lt(c, 4), (c + 1 : U32), (1 + U32.shln(1, U32.to_nat((e + 1 : U32))) + U32.shln((c .&. 1 : U32), U32.to_nat(e)) : U32))

def dist_extra(+c: U32) -> U32:
  pick(U32.is_lt(c, 4), 0, ((c - 2) >> 1n : U32))

# Primary decode tables
# ---------------------
# A table of 2^root entries, read at the next bits (an index past its size
# wraps, which drops the bits above the root). An entry says the length of
# the code the bits start with and what it stands for; a code longer than
# the root has none (a miss), and the canonical walk takes it.
#
# KP, the code-length code's: length << 16 | symbol, a miss 0. The others
# carry what the block loop needs, payload << 4 | length, a miss 2^31
# (above every entry). A literal/length payload is the literal, 256 for
# the end of block, or 4096 | extra << 9 | base for a length; a distance's
# is base | extra << 16. A payload is cut to 26 bits (the real ones are
# under 2^20), so it fits beside the length. KL is a dynamic block's
# literal/length table, KF the fixed block's (288 symbols, no code over 9
# bits), KD a distance table
type Tk is Data:
  KP{}
  KL{}
  KF{}
  KD{}

def tk_root(+k: Tk) -> U32:
  match k:
    case KP{}:
      9
    case KL{}:
      11
    case KF{}:
      9
    case KD{}:
      8

def tk_miss(+k: Tk) -> U32:
  match k:
    case KP{}:
      0
    case KL{}:
      2147483648
    case KF{}:
      2147483648
    case KD{}:
      2147483648

# No symbol (286 and 287, distance codes 30 and 31, and the canonical
# walk's miss, 287: hd_at) has a payload no length's or distance's is:
# 16385 (a length's is below 2^14; the unchecked steps read it as length
# 1, which pgzip's lanes need not be 0) and 2^20 (a distance's is below).
# Length code 284 has bit 13 set too: the fast loop (a length's payload
# below 2^13) leaves it to the checked step, which rejects extra bits 31
# (RFC 1951 3.2.5: 284 is 227-257; 258 is 285's)
def rich_of(+dist: Bool, +i: U32) -> U32:
  match dist:
    case False{}:
      pick(U32.is_lt(i, 257), i, pick(U32.is_lt(i, 286), (4096 .|. (b2u(U32.is_eq(i, 284)) << 13n) .|. (len_extra((i - 257 : U32)) << 9n) .|. len_base((i - 257 : U32)) : U32), 16385))
    case True{}:
      pick(U32.is_lt(i, 30), (dist_base(i) .|. (dist_extra(i) << 16n) : U32), 1048576)

def rich(+dist: Bool, +i: U32) -> U32:
  (rich_of(dist, i) .&. 67108863 : U32)

# the entry of symbol i, its code l bits long
def tk_ent(+k: Tk, +l: U32, +i: U32) -> U32:
  match k:
    case KP{}:
      ((l << 16n) .|. i : U32)
    case KL{}:
      ((rich(False{}, i) << 4n) .|. l : U32)
    case KF{}:
      ((rich(False{}, i) << 4n) .|. l : U32)
    case KD{}:
      ((rich(True{}, i) << 4n) .|. l : U32)

# the block loop's table of n symbols
def tk_lit(fixed: Bool) -> Tk:
  match fixed:
    case True{}:
      KF{}
    case False{}:
      KL{}

def tk_of(dist: Bool, +n: U32) -> Tk:
  match dist:
    case True{}:
      KD{}
    case False{}:
      tk_lit(U32.is_eq(n, 288))

def hrev(n: Nat, +c: U32, +acc: U32) -> U32:
  match n:
    case 0n:
      acc
    case 1n+p:
      hrev(p, (c >> 1n : U32), ((acc << 1n) .|. (c .&. 1) : U32))

def hfast_fill(n: Nat, fast: Array<U32>, +at: U32, +step: U32, +v: U32) -> Array<U32>:
  match n:
    case 0n:
      fast
    case 1n+p:
      hfast_fill(p, Array.set(U32, fast, at, v), (at + step : U32), step, v)

type Hn is Type:
  Hn{cnt: Array<U32>, next: Array<U32>}

def hn_at(r: Array<U32> & U32, next: Array<U32>, +l: U32, +code: U32) -> Hn & U32:
  (cnt, c) = r
  +cd = ((code + c) << 1n : U32)
  (Hn{cnt, Array.set(U32, next, (l + 1 : U32), cd)}, cd)

def hn_loop(n: Nat, st: Hn & U32, +l: U32) -> Hn:
  match n, st:
    case 0n, (r, code):
      r
    case 1n+p, (Hn{cnt, next}, code):
      hn_loop(p, hn_at(Array.get(U32, cnt, l), next, l, code), (l + 1 : U32))

def hn_next(st: Hn) -> Array<U32>:
  match st:
    case Hn{cnt, next}:
      next

type Hf is Type:
  Hf{lens: Array<U32>, next: Array<U32>, fast: Array<U32>}

def hf_code(r: Array<U32> & U32, lens: Array<U32>, fast: Array<U32>, +i: U32, +l: U32, +k: Tk) -> Hf:
  (next, code) = r
  +cc = code
  +rev = hrev(U32.to_nat(l), cc, 0)
  +count = U32.shln(1, U32.to_nat((tk_root(k) - l : U32)))
  Hf{lens, Array.set(U32, next, l, (cc + 1 : U32)), hfast_fill(U32.to_nat(count), fast, rev, U32.shln(1, U32.to_nat(l)), tk_ent(k, l, i))}

def hf_live(lens: Array<U32>, next: Array<U32>, fast: Array<U32>, +i: U32, +l: U32, +k: Tk, live: Bool) -> Hf:
  match live:
    case True{}:
      hf_code(Array.get(U32, next, l), lens, fast, i, l, k)
    case False{}:
      Hf{lens, next, fast}

def hf_at(r: Array<U32> & U32, next: Array<U32>, fast: Array<U32>, +i: U32, +k: Tk) -> Hf:
  (lens, l) = r
  +ll = l
  hf_live(lens, next, fast, i, ll, k, U32.is_ne(ll, 0) && U32.is_le(ll, tk_root(k)))

def hf_loop(n: Nat, st: Hf, +i: U32, +k: Tk) -> Hf:
  match n, st:
    case 0n, r:
      r
    case 1n+p, Hf{lens, next, fast}:
      hf_loop(p, hf_at(Array.get(U32, lens, i), next, fast, i, k), (i + 1 : U32), k)

def hf_fast(st: Hf) -> Array<U32>:
  match st:
    case Hf{lens, next, fast}:
      fast

def hfast_of(lens: Array<U32>, cnt: Array<U32>, +n: U32, +k: Tk) -> Array<U32>:
  hf_fast(hf_loop(U32.to_nat(n), Hf{lens, hn_next(hn_loop(15n, (Hn{Array.set(U32, cnt, 0, 0), Array.new(U32, 4n, 0)}, 0), 0)), Array.new(U32, U32.to_nat(tk_root(k)), tk_miss(k))}, 0, k))

def huf_with_fast(r: Array<U32> & Array<U32>, lens: Array<U32>, sym: Array<U32>, +n: U32, +k: Tk) -> Huf:
  (cnt, code_cnt) = r
  Huf{cnt, sym, hfast_of(lens, code_cnt, n, k)}

def huf_of_pl(st: Pl, cnt: Array<U32>, +n: U32, +k: Tk) -> Huf:
  match st:
    case Pl{lens, offs, sym}:
      huf_with_fast(Array.clone(U32, cnt), lens, sym, n, k)

def huf_of_of(st: Of, lens: Array<U32>, +n: U32, +k: Tk) -> Huf:
  match st:
    case Of{cnt, offs}:
      huf_of_pl(place_loop(U32.to_nat(n), Pl{lens, offs, Array.new(U32, 9n, 0)}, 0), cnt, n, k)

def huf_of_cs(st: Cs, +n: U32, +k: Tk) -> Huf:
  match st:
    case Cs{lens, cnt}:
      huf_of_of(offs_loop(15n, (Of{Array.set(U32, cnt, 0, 0), Array.new(U32, 4n, 0)}, 0), 1), lens, n, k)

# the table of kind k for n code lengths
def huf_build(lens: Array<U32>, +n: U32, +k: Tk) -> Huf:
  huf_of_cs(cnt_loop(U32.to_nat(n), Cs{lens, Array.new(U32, 4n, 0)}, 0), n, k)

# the block loop's
def rich_build(lens: Array<U32>, +n: U32, +dist: Bool) -> Huf:
  huf_build(lens, n, tk_of(dist, n))

# decoding walks the lengths over a peeked window; hit says the code is
# complete and at is its symbol's index
type Hl is Type:
  Hl{cnt: Array<U32>, buf: U32, len: U32, code: U32, first: U32, index: U32, at: U32, hit: Bool}

def hl_step(rc: Array<U32> & U32, +buf: U32, +len: U32, +code: U32, +first: U32, +index: U32) -> Hl:
  (cnt, count) = rc
  +code2 = (code .|. (U32.shrn(buf, U32.to_nat(len)) .&. 1) : U32)
  +cc = count
  Hl{cnt, buf, (len + 1 : U32), (code2 << 1n : U32), ((first + cc) << 1n : U32), (index + cc : U32), (index + (code2 - first) : U32), U32.is_lt((code2 - first : U32), cc)}

def hl_loop(n: Nat, st: Hl) -> Hl:
  match n, st:
    case 0n, r:
      r
    case 1n+p, Hl{cnt, buf, len, code, first, index, at, hit}:
      match hit:
        case True{}:
          Hl{cnt, buf, len, code, first, index, at, True{}}
        case False{}:
          +l = len
          hl_loop(p, hl_step(Array.get(U32, cnt, (l + 1 : U32)), buf, l, code, first, index))

# a decoded symbol with the reader and the table handed back
type Hd is Type:
  Hd{br: Br, h: Huf, sym: U32}

def hd_of(rs: Array<U32> & U32, cnt: Array<U32>, fast: Array<U32>, a: Array<U32>, +pos: U32, +n: U32, +buf: U32, +bits: U32, +len: U32) -> Hd:
  (sym, v) = rs
  Hd{Br{a, pos, n, U32.shrn(buf, U32.to_nat(len)), (bits - len : U32)}, Huf{cnt, sym, fast}, v}

# no code matched (an incomplete code's unused pattern): symbol 287, which
# is none (rich_of)
def hd_at(st: Hl, sym: Array<U32>, fast: Array<U32>, a: Array<U32>, +pos: U32, +n: U32, +bits: U32) -> Hd:
  match st:
    case Hl{cnt, buf, len, code, first, index, at, hit}:
      match hit:
        case True{}:
          hd_of(Array.get(U32, sym, at), cnt, fast, a, pos, n, buf, bits, len)
        case False{}:
          hd_of((sym, 287), cnt, fast, a, pos, n, buf, bits, len)

def huf_walk(br: Br, h: Huf) -> Hd:
  match br, h:
    case Br{a, pos, n, buf, cnt}, Huf{hc, sym, fast}:
      +b = buf
      hd_at(hl_loop(15n, Hl{hc, b, 0, 0, 0, 0, 0, False{}}), sym, fast, a, pos, n, cnt)

def hd_fast(br: Br, cnt: Array<U32>, sym: Array<U32>, fast: Array<U32>, +v: U32) -> Hd:
  match br:
    case Br{a, pos, n, buf, bits}:
      +len = (v >> 16n : U32)
      Hd{Br{a, pos, n, U32.shrn(buf, U32.to_nat(len)), (bits - len : U32)}, Huf{cnt, sym, fast}, (v .&. 65535 : U32)}

def huf_fast_run(fast: Array<U32>, br: Br, cnt: Array<U32>, sym: Array<U32>, +v: U32, hit: Bool) -> Hd:
  match hit:
    case True{}:
      hd_fast(br, cnt, sym, fast, v)
    case False{}:
      huf_walk(br, Huf{cnt, sym, fast})

def huf_fast_pick(r: Array<U32> & U32, br: Br, cnt: Array<U32>, sym: Array<U32>) -> Hd:
  (fast, v) = r
  +vv = v
  huf_fast_run(fast, br, cnt, sym, vv, U32.is_ne(vv, 0))

def huf_fast_at(br: Br, h: Huf) -> Hd:
  match br, h:
    case Br{a, pos, n, buf, bits}, Huf{cnt, sym, fast}:
      +b = buf
      huf_fast_pick(Array.get(U32, fast, (b .&. 511 : U32)), Br{a, pos, n, b, bits}, cnt, sym)

def huf_decode(br: Br, h: Huf) -> Hd:
  huf_fast_at(br_ready(br, 15), h)

# Inflate
# -------
# the length and distance bases and extra bits of RFC 1951, by formula:
# lengths run 3..10 one per code, then fours of codes sharing an extra
# bit count, with 258 last; distances 1..4, then pairs

# the order the code-length code lengths are sent in, five bits an
# entry, six entries a word
def cl_order(+i: U32) -> U32:
  (U32.shrn(pick(U32.is_lt(i, 6), 243288624, pick(U32.is_lt(i, 12), 145926345, pick(U32.is_lt(i, 18), 48313452, 15))), U32.to_nat((5 * (i % 6) : U32))) .&. 31 : U32)

# The inflate output is packed four bytes per word. Its exact byte capacity
# comes from the gzip ISIZE trailer, so decoding neither grows a byte-per-word
# array nor makes a second pass to pack it afterwards.
type Inf is Type:
  Inf{br: Br, out: Array<U32>, cap: U32, pos: U32, last: Bool}

# a block's tables
type Hs is Type:
  Hs{lit: Huf, dst: Huf}

# the fixed block's rich tables, written out: what rich_build makes
# from RFC 1951's fixed lengths (literal/lengths 8 up to 143, 9 to 255, 7
# to 279, 8 to 287; 5 for every distance). A
# conversion that meets them walks one constant instead of building both
# tables. proof/gen_fixtab.py writes them; proof/hfix.bend's FT proves
# them the spec's tables
def fixed_rich() -> Hs:
  Hs{Huf{ANode{ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{24}}}}, ANode{ANode{ANode{ALeaf{152}, ALeaf{112}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}}, ANode{ANode{ANode{ANode{ANode{ANode{ANode{ANode{ANode{ALeaf{256}, ALeaf{257}}, ANode{ALeaf{258}, ALeaf{259}}}, ANode{ANode{ALeaf{260}, ALeaf{261}}, ANode{ALeaf{262}, ALeaf{263}}}}, ANode{ANode{ANode{ALeaf{264}, ALeaf{265}}, ANode{ALeaf{266}, ALeaf{267}}}, ANode{ANode{ALeaf{268}, ALeaf{269}}, ANode{ALeaf{270}, ALeaf{271}}}}}, ANode{ANode{ANode{ANode{ALeaf{272}, ALeaf{273}}, ANode{ALeaf{274}, ALeaf{275}}}, ANode{ANode{ALeaf{276}, ALeaf{277}}, ANode{ALeaf{278}, ALeaf{279}}}}, ANode{ANode{ANode{ALeaf{0}, ALeaf{1}}, ANode{ALeaf{2}, ALeaf{3}}}, ANode{ANode{ALeaf{4}, ALeaf{5}}, ANode{ALeaf{6}, ALeaf{7}}}}}}, ANode{ANode{ANode{ANode{ANode{ALeaf{8}, ALeaf{9}}, ANode{ALeaf{10}, ALeaf{11}}}, ANode{ANode{ALeaf{12}, ALeaf{13}}, ANode{ALeaf{14}, ALeaf{15}}}}, ANode{ANode{ANode{ALeaf{16}, ALeaf{17}}, ANode{ALeaf{18}, ALeaf{19}}}, ANode{ANode{ALeaf{20}, ALeaf{21}}, ANode{ALeaf{22}, ALeaf{23}}}}}, ANode{ANode{ANode{ANode{ALeaf{24}, ALeaf{25}}, ANode{ALeaf{26}, ALeaf{27}}}, ANode{ANode{ALeaf{28}, ALeaf{29}}, ANode{ALeaf{30}, ALeaf{31}}}}, ANode{ANode{ANode{ALeaf{32}, ALeaf{33}}, ANode{ALeaf{34}, ALeaf{35}}}, ANode{ANode{ALeaf{36}, ALeaf{37}}, ANode{ALeaf{38}, ALeaf{39}}}}}}}, ANode{ANode{ANode{ANode{ANode{ANode{ALeaf{40}, ALeaf{41}}, ANode{ALeaf{42}, ALeaf{43}}}, ANode{ANode{ALeaf{44}, ALeaf{45}}, ANode{ALeaf{46}, ALeaf{47}}}}, ANode{ANode{ANode{ALeaf{48}, ALeaf{49}}, ANode{ALeaf{50}, ALeaf{51}}}, ANode{ANode{ALeaf{52}, ALeaf{53}}, ANode{ALeaf{54}, ALeaf{55}}}}}, ANode{ANode{ANode{ANode{ALeaf{56}, ALeaf{57}}, ANode{ALeaf{58}, ALeaf{59}}}, ANode{ANode{ALeaf{60}, ALeaf{61}}, ANode{ALeaf{62}, ALeaf{63}}}}, ANode{ANode{ANode{ALeaf{64}, ALeaf{65}}, ANode{ALeaf{66}, ALeaf{67}}}, ANode{ANode{ALeaf{68}, ALeaf{69}}, ANode{ALeaf{70}, ALeaf{71}}}}}}, ANode{ANode{ANode{ANode{ANode{ALeaf{72}, ALeaf{73}}, ANode{ALeaf{74}, ALeaf{75}}}, ANode{ANode{ALeaf{76}, ALeaf{77}}, ANode{ALeaf{78}, ALeaf{79}}}}, ANode{ANode{ANode{ALeaf{80}, ALeaf{81}}, ANode{ALeaf{82}, ALeaf{83}}}, ANode{ANode{ALeaf{84}, ALeaf{85}}, ANode{ALeaf{86}, ALeaf{87}}}}}, ANode{ANode{ANode{ANode{ALeaf{88}, ALeaf{89}}, ANode{ALeaf{90}, ALeaf{91}}}, ANode{ANode{ALeaf{92}, ALeaf{93}}, ANode{ALeaf{94}, ALeaf{95}}}}, ANode{ANode{ANode{ALeaf{96}, ALeaf{97}}, ANode{ALeaf{98}, ALeaf{99}}}, ANode{ANode{ALeaf{100}, ALeaf{101}}, ANode{ALeaf{102}, ALeaf{103}}}}}}}}, ANode{ANode{ANode{ANode{ANode{ANode{ANode{ALeaf{104}, ALeaf{105}}, ANode{ALeaf{106}, ALeaf{107}}}, ANode{ANode{ALeaf{108}, ALeaf{109}}, ANode{ALeaf{110}, ALeaf{111}}}}, ANode{ANode{ANode{ALeaf{112}, ALeaf{113}}, ANode{ALeaf{114}, ALeaf{115}}}, ANode{ANode{ALeaf{116}, ALeaf{117}}, ANode{ALeaf{118}, ALeaf{119}}}}}, ANode{ANode{ANode{ANode{ALeaf{120}, ALeaf{121}}, ANode{ALeaf{122}, ALeaf{123}}}, ANode{ANode{ALeaf{124}, ALeaf{125}}, ANode{ALeaf{126}, ALeaf{127}}}}, ANode{ANode{ANode{ALeaf{128}, ALeaf{129}}, ANode{ALeaf{130}, ALeaf{131}}}, ANode{ANode{ALeaf{132}, ALeaf{133}}, ANode{ALeaf{134}, ALeaf{135}}}}}}, ANode{ANode{ANode{ANode{ANode{ALeaf{136}, ALeaf{137}}, ANode{ALeaf{138}, ALeaf{139}}}, ANode{ANode{ALeaf{140}, ALeaf{141}}, ANode{ALeaf{142}, ALeaf{143}}}}, ANode{ANode{ANode{ALeaf{280}, ALeaf{281}}, ANode{ALeaf{282}, ALeaf{283}}}, ANode{ANode{ALeaf{284}, ALeaf{285}}, ANode{ALeaf{286}, ALeaf{287}}}}}, ANode{ANode{ANode{ANode{ALeaf{144}, ALeaf{145}}, ANode{ALeaf{146}, ALeaf{147}}}, ANode{ANode{ALeaf{148}, ALeaf{149}}, ANode{ALeaf{150}, ALeaf{151}}}}, ANode{ANode{ANode{ALeaf{152}, ALeaf{153}}, ANode{ALeaf{154}, ALeaf{155}}}, ANode{ANode{ALeaf{156}, ALeaf{157}}, ANode{ALeaf{158}, ALeaf{159}}}}}}}, ANode{ANode{ANode{ANode{ANode{ANode{ALeaf{160}, ALeaf{161}}, ANode{ALeaf{162}, ALeaf{163}}}, ANode{ANode{ALeaf{164}, ALeaf{165}}, ANode{ALeaf{166}, ALeaf{167}}}}, ANode{ANode{ANode{ALeaf{168}, ALeaf{169}}, ANode{ALeaf{170}, ALeaf{171}}}, ANode{ANode{ALeaf{172}, ALeaf{173}}, ANode{ALeaf{174}, ALeaf{175}}}}}, ANode{ANode{ANode{ANode{ALeaf{176}, ALeaf{177}}, ANode{ALeaf{178}, ALeaf{179}}}, ANode{ANode{ALeaf{180}, ALeaf{181}}, ANode{ALeaf{182}, ALeaf{183}}}}, ANode{ANode{ANode{ALeaf{184}, ALeaf{185}}, ANode{ALeaf{186}, ALeaf{187}}}, ANode{ANode{ALeaf{188}, ALeaf{189}}, ANode{ALeaf{190}, ALeaf{191}}}}}}, ANode{ANode{ANode{ANode{ANode{ALeaf{192}, ALeaf{193}}, ANode{ALeaf{194}, ALeaf{195}}}, ANode{ANode{ALeaf{196}, ALeaf{197}}, ANode{ALeaf{198}, ALeaf{199}}}}, ANode{ANode{ANode{ALeaf{200}, ALeaf{201}}, ANode{ALeaf{202}, ALeaf{203}}}, ANode{ANode{ALeaf{204}, ALeaf{205}}, ANode{ALeaf{206}, ALeaf{207}}}}}, ANode{ANode{ANode{ANode{ALeaf{208}, ALeaf{209}}, ANode{ALeaf{210}, ALeaf{211}}}, ANode{ANode{ALeaf{212}, ALeaf{213}}, ANode{ALeaf{214}, ALeaf{215}}}}, ANode{ANode{ANode{ALeaf{216}, ALeaf{217}}, ANode{ALeaf{218}, ALeaf{219}}}, ANode{ANode{ALeaf{220}, ALeaf{221}}, ANode{ALeaf{222}, ALeaf{223}}}}}}}}}, ANode{ANode{ANode{ANode{ANode{ANode{ANode{ANode{ALeaf{224}, ALeaf{225}}, ANode{ALeaf{226}, ALeaf{227}}}, ANode{ANode{ALeaf{228}, ALeaf{229}}, ANode{ALeaf{230}, ALeaf{231}}}}, ANode{ANode{ANode{ALeaf{232}, ALeaf{233}}, ANode{ALeaf{234}, ALeaf{235}}}, ANode{ANode{ALeaf{236}, ALeaf{237}}, ANode{ALeaf{238}, ALeaf{239}}}}}, ANode{ANode{ANode{ANode{ALeaf{240}, ALeaf{241}}, ANode{ALeaf{242}, ALeaf{243}}}, ANode{ANode{ALeaf{244}, ALeaf{245}}, ANode{ALeaf{246}, ALeaf{247}}}}, ANode{ANode{ANode{ALeaf{248}, ALeaf{249}}, ANode{ALeaf{250}, ALeaf{251}}}, ANode{ANode{ALeaf{252}, ALeaf{253}}, ANode{ALeaf{254}, ALeaf{255}}}}}}, ANode{ANode{ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}, ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}}, ANode{ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}, ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}}}}, ANode{ANode{ANode{ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}, ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}}, ANode{ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}, ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}}}, ANode{ANode{ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}, ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}}, ANode{ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}, ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}}}}}, ANode{ANode{ANode{ANode{ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}, ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}}, ANode{ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}, ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}}}, ANode{ANode{ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}, ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}}, ANode{ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}, ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}}}}, ANode{ANode{ANode{ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}, ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}}, ANode{ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}, ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}}}, ANode{ANode{ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}, ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}}, ANode{ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}, ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}}}}}}}, ANode{ANode{ANode{ANode{ANode{ANode{ANode{ANode{ANode{ALeaf{4103}, ALeaf{1288}}, ANode{ALeaf{264}, ALeaf{100152}}}, ANode{ANode{ALeaf{82423}, ALeaf{1800}}, ANode{ALeaf{776}, ALeaf{3081}}}}, ANode{ANode{ANode{ALeaf{65703}, ALeaf{1544}}, ANode{ALeaf{520}, ALeaf{2569}}}, ANode{ANode{ALeaf{8}, ALeaf{2056}}, ANode{ALeaf{1032}, ALeaf{3593}}}}}, ANode{ANode{ANode{ANode{ALeaf{65639}, ALeaf{1416}}, ANode{ALeaf{392}, ALeaf{2313}}}, ANode{ANode{ALeaf{91063}, ALeaf{1928}}, ANode{ALeaf{904}, ALeaf{3337}}}}, ANode{ANode{ANode{ALeaf{74007}, ALeaf{1672}}, ANode{ALeaf{648}, ALeaf{2825}}}, ANode{ANode{ALeaf{136}, ALeaf{2184}}, ANode{ALeaf{1160}, ALeaf{3849}}}}}}, ANode{ANode{ANode{ANode{ANode{ALeaf{65607}, ALeaf{1352}}, ANode{ALeaf{328}, ALeaf{241208}}}, ANode{ANode{ALeaf{90807}, ALeaf{1864}}, ANode{ALeaf{840}, ALeaf{3209}}}}, ANode{ANode{ANode{ALeaf{73943}, ALeaf{1608}}, ANode{ALeaf{584}, ALeaf{2697}}}, ANode{ANode{ALeaf{72}, ALeaf{2120}}, ANode{ALeaf{1096}, ALeaf{3721}}}}}, ANode{ANode{ANode{ANode{ALeaf{65671}, ALeaf{1480}}, ANode{ALeaf{456}, ALeaf{2441}}}, ANode{ANode{ALeaf{99639}, ALeaf{1992}}, ANode{ALeaf{968}, ALeaf{3465}}}}, ANode{ANode{ANode{ALeaf{82295}, ALeaf{1736}}, ANode{ALeaf{712}, ALeaf{2953}}}, ANode{ANode{ALeaf{200}, ALeaf{2248}}, ANode{ALeaf{1224}, ALeaf{3977}}}}}}}, ANode{ANode{ANode{ANode{ANode{ANode{ALeaf{65591}, ALeaf{1320}}, ANode{ALeaf{296}, ALeaf{109112}}}, ANode{ANode{ALeaf{90679}, ALeaf{1832}}, ANode{ALeaf{808}, ALeaf{3145}}}}, ANode{ANode{ANode{ALeaf{73911}, ALeaf{1576}}, ANode{ALeaf{552}, ALeaf{2633}}}, ANode{ANode{ALeaf{40}, ALeaf{2088}}, ANode{ALeaf{1064}, ALeaf{3657}}}}}, ANode{ANode{ANode{ANode{ALeaf{65655}, ALeaf{1448}}, ANode{ALeaf{424}, ALeaf{2377}}}, ANode{ANode{ALeaf{99383}, ALeaf{1960}}, ANode{ALeaf{936}, ALeaf{3401}}}}, ANode{ANode{ANode{ALeaf{82231}, ALeaf{1704}}, ANode{ALeaf{680}, ALeaf{2889}}}, ANode{ANode{ALeaf{168}, ALeaf{2216}}, ANode{ALeaf{1192}, ALeaf{3913}}}}}}, ANode{ANode{ANode{ANode{ANode{ALeaf{65623}, ALeaf{1384}}, ANode{ALeaf{360}, ALeaf{262168}}}, ANode{ANode{ALeaf{90935}, ALeaf{1896}}, ANode{ALeaf{872}, ALeaf{3273}}}}, ANode{ANode{ANode{ALeaf{73975}, ALeaf{1640}}, ANode{ALeaf{616}, ALeaf{2761}}}, ANode{ANode{ALeaf{104}, ALeaf{2152}}, ANode{ALeaf{1128}, ALeaf{3785}}}}}, ANode{ANode{ANode{ANode{ALeaf{65687}, ALeaf{1512}}, ANode{ALeaf{488}, ALeaf{2505}}}, ANode{ANode{ALeaf{99895}, ALeaf{2024}}, ANode{ALeaf{1000}, ALeaf{3529}}}}, ANode{ANode{ANode{ALeaf{82359}, ALeaf{1768}}, ANode{ALeaf{744}, ALeaf{3017}}}, ANode{ANode{ALeaf{232}, ALeaf{2280}}, ANode{ALeaf{1256}, ALeaf{4041}}}}}}}}, ANode{ANode{ANode{ANode{ANode{ANode{ANode{ALeaf{4103}, ALeaf{1304}}, ANode{ALeaf{280}, ALeaf{108600}}}, ANode{ANode{ALeaf{82423}, ALeaf{1816}}, ANode{ALeaf{792}, ALeaf{3113}}}}, ANode{ANode{ANode{ALeaf{65703}, ALeaf{1560}}, ANode{ALeaf{536}, ALeaf{2601}}}, ANode{ANode{ALeaf{24}, ALeaf{2072}}, ANode{ALeaf{1048}, ALeaf{3625}}}}}, ANode{ANode{ANode{ANode{ALeaf{65639}, ALeaf{1432}}, ANode{ALeaf{408}, ALeaf{2345}}}, ANode{ANode{ALeaf{91063}, ALeaf{1944}}, ANode{ALeaf{920}, ALeaf{3369}}}}, ANode{ANode{ANode{ALeaf{74007}, ALeaf{1688}}, ANode{ALeaf{664}, ALeaf{2857}}}, ANode{ANode{ALeaf{152}, ALeaf{2200}}, ANode{ALeaf{1176}, ALeaf{3881}}}}}}, ANode{ANode{ANode{ANode{ANode{ALeaf{65607}, ALeaf{1368}}, ANode{ALeaf{344}, ALeaf{69672}}}, ANode{ANode{ALeaf{90807}, ALeaf{1880}}, ANode{ALeaf{856}, ALeaf{3241}}}}, ANode{ANode{ANode{ALeaf{73943}, ALeaf{1624}}, ANode{ALeaf{600}, ALeaf{2729}}}, ANode{ANode{ALeaf{88}, ALeaf{2136}}, ANode{ALeaf{1112}, ALeaf{3753}}}}}, ANode{ANode{ANode{ANode{ALeaf{65671}, ALeaf{1496}}, ANode{ALeaf{472}, ALeaf{2473}}}, ANode{ANode{ALeaf{99639}, ALeaf{2008}}, ANode{ALeaf{984}, ALeaf{3497}}}}, ANode{ANode{ANode{ALeaf{82295}, ALeaf{1752}}, ANode{ALeaf{728}, ALeaf{2985}}}, ANode{ANode{ALeaf{216}, ALeaf{2264}}, ANode{ALeaf{1240}, ALeaf{4009}}}}}}}, ANode{ANode{ANode{ANode{ANode{ANode{ALeaf{65591}, ALeaf{1336}}, ANode{ALeaf{312}, ALeaf{109624}}}, ANode{ANode{ALeaf{90679}, ALeaf{1848}}, ANode{ALeaf{824}, ALeaf{3177}}}}, ANode{ANode{ANode{ALeaf{73911}, ALeaf{1592}}, ANode{ALeaf{568}, ALeaf{2665}}}, ANode{ANode{ALeaf{56}, ALeaf{2104}}, ANode{ALeaf{1080}, ALeaf{3689}}}}}, ANode{ANode{ANode{ANode{ALeaf{65655}, ALeaf{1464}}, ANode{ALeaf{440}, ALeaf{2409}}}, ANode{ANode{ALeaf{99383}, ALeaf{1976}}, ANode{ALeaf{952}, ALeaf{3433}}}}, ANode{ANode{ANode{ALeaf{82231}, ALeaf{1720}}, ANode{ALeaf{696}, ALeaf{2921}}}, ANode{ANode{ALeaf{184}, ALeaf{2232}}, ANode{ALeaf{1208}, ALeaf{3945}}}}}}, ANode{ANode{ANode{ANode{ANode{ALeaf{65623}, ALeaf{1400}}, ANode{ALeaf{376}, ALeaf{262168}}}, ANode{ANode{ALeaf{90935}, ALeaf{1912}}, ANode{ALeaf{888}, ALeaf{3305}}}}, ANode{ANode{ANode{ALeaf{73975}, ALeaf{1656}}, ANode{ALeaf{632}, ALeaf{2793}}}, ANode{ANode{ALeaf{120}, ALeaf{2168}}, ANode{ALeaf{1144}, ALeaf{3817}}}}}, ANode{ANode{ANode{ANode{ALeaf{65687}, ALeaf{1528}}, ANode{ALeaf{504}, ALeaf{2537}}}, ANode{ANode{ALeaf{99895}, ALeaf{2040}}, ANode{ALeaf{1016}, ALeaf{3561}}}}, ANode{ANode{ANode{ALeaf{82359}, ALeaf{1784}}, ANode{ALeaf{760}, ALeaf{3049}}}, ANode{ANode{ALeaf{248}, ALeaf{2296}}, ANode{ALeaf{1272}, ALeaf{4073}}}}}}}}}, ANode{ANode{ANode{ANode{ANode{ANode{ANode{ANode{ALeaf{4103}, ALeaf{1288}}, ANode{ALeaf{264}, ALeaf{100152}}}, ANode{ANode{ALeaf{82423}, ALeaf{1800}}, ANode{ALeaf{776}, ALeaf{3097}}}}, ANode{ANode{ANode{ALeaf{65703}, ALeaf{1544}}, ANode{ALeaf{520}, ALeaf{2585}}}, ANode{ANode{ALeaf{8}, ALeaf{2056}}, ANode{ALeaf{1032}, ALeaf{3609}}}}}, ANode{ANode{ANode{ANode{ALeaf{65639}, ALeaf{1416}}, ANode{ALeaf{392}, ALeaf{2329}}}, ANode{ANode{ALeaf{91063}, ALeaf{1928}}, ANode{ALeaf{904}, ALeaf{3353}}}}, ANode{ANode{ANode{ALeaf{74007}, ALeaf{1672}}, ANode{ALeaf{648}, ALeaf{2841}}}, ANode{ANode{ALeaf{136}, ALeaf{2184}}, ANode{ALeaf{1160}, ALeaf{3865}}}}}}, ANode{ANode{ANode{ANode{ANode{ALeaf{65607}, ALeaf{1352}}, ANode{ALeaf{328}, ALeaf{241208}}}, ANode{ANode{ALeaf{90807}, ALeaf{1864}}, ANode{ALeaf{840}, ALeaf{3225}}}}, ANode{ANode{ANode{ALeaf{73943}, ALeaf{1608}}, ANode{ALeaf{584}, ALeaf{2713}}}, ANode{ANode{ALeaf{72}, ALeaf{2120}}, ANode{ALeaf{1096}, ALeaf{3737}}}}}, ANode{ANode{ANode{ANode{ALeaf{65671}, ALeaf{1480}}, ANode{ALeaf{456}, ALeaf{2457}}}, ANode{ANode{ALeaf{99639}, ALeaf{1992}}, ANode{ALeaf{968}, ALeaf{3481}}}}, ANode{ANode{ANode{ALeaf{82295}, ALeaf{1736}}, ANode{ALeaf{712}, ALeaf{2969}}}, ANode{ANode{ALeaf{200}, ALeaf{2248}}, ANode{ALeaf{1224}, ALeaf{3993}}}}}}}, ANode{ANode{ANode{ANode{ANode{ANode{ALeaf{65591}, ALeaf{1320}}, ANode{ALeaf{296}, ALeaf{109112}}}, ANode{ANode{ALeaf{90679}, ALeaf{1832}}, ANode{ALeaf{808}, ALeaf{3161}}}}, ANode{ANode{ANode{ALeaf{73911}, ALeaf{1576}}, ANode{ALeaf{552}, ALeaf{2649}}}, ANode{ANode{ALeaf{40}, ALeaf{2088}}, ANode{ALeaf{1064}, ALeaf{3673}}}}}, ANode{ANode{ANode{ANode{ALeaf{65655}, ALeaf{1448}}, ANode{ALeaf{424}, ALeaf{2393}}}, ANode{ANode{ALeaf{99383}, ALeaf{1960}}, ANode{ALeaf{936}, ALeaf{3417}}}}, ANode{ANode{ANode{ALeaf{82231}, ALeaf{1704}}, ANode{ALeaf{680}, ALeaf{2905}}}, ANode{ANode{ALeaf{168}, ALeaf{2216}}, ANode{ALeaf{1192}, ALeaf{3929}}}}}}, ANode{ANode{ANode{ANode{ANode{ALeaf{65623}, ALeaf{1384}}, ANode{ALeaf{360}, ALeaf{262168}}}, ANode{ANode{ALeaf{90935}, ALeaf{1896}}, ANode{ALeaf{872}, ALeaf{3289}}}}, ANode{ANode{ANode{ALeaf{73975}, ALeaf{1640}}, ANode{ALeaf{616}, ALeaf{2777}}}, ANode{ANode{ALeaf{104}, ALeaf{2152}}, ANode{ALeaf{1128}, ALeaf{3801}}}}}, ANode{ANode{ANode{ANode{ALeaf{65687}, ALeaf{1512}}, ANode{ALeaf{488}, ALeaf{2521}}}, ANode{ANode{ALeaf{99895}, ALeaf{2024}}, ANode{ALeaf{1000}, ALeaf{3545}}}}, ANode{ANode{ANode{ALeaf{82359}, ALeaf{1768}}, ANode{ALeaf{744}, ALeaf{3033}}}, ANode{ANode{ALeaf{232}, ALeaf{2280}}, ANode{ALeaf{1256}, ALeaf{4057}}}}}}}}, ANode{ANode{ANode{ANode{ANode{ANode{ANode{ALeaf{4103}, ALeaf{1304}}, ANode{ALeaf{280}, ALeaf{108600}}}, ANode{ANode{ALeaf{82423}, ALeaf{1816}}, ANode{ALeaf{792}, ALeaf{3129}}}}, ANode{ANode{ANode{ALeaf{65703}, ALeaf{1560}}, ANode{ALeaf{536}, ALeaf{2617}}}, ANode{ANode{ALeaf{24}, ALeaf{2072}}, ANode{ALeaf{1048}, ALeaf{3641}}}}}, ANode{ANode{ANode{ANode{ALeaf{65639}, ALeaf{1432}}, ANode{ALeaf{408}, ALeaf{2361}}}, ANode{ANode{ALeaf{91063}, ALeaf{1944}}, ANode{ALeaf{920}, ALeaf{3385}}}}, ANode{ANode{ANode{ALeaf{74007}, ALeaf{1688}}, ANode{ALeaf{664}, ALeaf{2873}}}, ANode{ANode{ALeaf{152}, ALeaf{2200}}, ANode{ALeaf{1176}, ALeaf{3897}}}}}}, ANode{ANode{ANode{ANode{ANode{ALeaf{65607}, ALeaf{1368}}, ANode{ALeaf{344}, ALeaf{69672}}}, ANode{ANode{ALeaf{90807}, ALeaf{1880}}, ANode{ALeaf{856}, ALeaf{3257}}}}, ANode{ANode{ANode{ALeaf{73943}, ALeaf{1624}}, ANode{ALeaf{600}, ALeaf{2745}}}, ANode{ANode{ALeaf{88}, ALeaf{2136}}, ANode{ALeaf{1112}, ALeaf{3769}}}}}, ANode{ANode{ANode{ANode{ALeaf{65671}, ALeaf{1496}}, ANode{ALeaf{472}, ALeaf{2489}}}, ANode{ANode{ALeaf{99639}, ALeaf{2008}}, ANode{ALeaf{984}, ALeaf{3513}}}}, ANode{ANode{ANode{ALeaf{82295}, ALeaf{1752}}, ANode{ALeaf{728}, ALeaf{3001}}}, ANode{ANode{ALeaf{216}, ALeaf{2264}}, ANode{ALeaf{1240}, ALeaf{4025}}}}}}}, ANode{ANode{ANode{ANode{ANode{ANode{ALeaf{65591}, ALeaf{1336}}, ANode{ALeaf{312}, ALeaf{109624}}}, ANode{ANode{ALeaf{90679}, ALeaf{1848}}, ANode{ALeaf{824}, ALeaf{3193}}}}, ANode{ANode{ANode{ALeaf{73911}, ALeaf{1592}}, ANode{ALeaf{568}, ALeaf{2681}}}, ANode{ANode{ALeaf{56}, ALeaf{2104}}, ANode{ALeaf{1080}, ALeaf{3705}}}}}, ANode{ANode{ANode{ANode{ALeaf{65655}, ALeaf{1464}}, ANode{ALeaf{440}, ALeaf{2425}}}, ANode{ANode{ALeaf{99383}, ALeaf{1976}}, ANode{ALeaf{952}, ALeaf{3449}}}}, ANode{ANode{ANode{ALeaf{82231}, ALeaf{1720}}, ANode{ALeaf{696}, ALeaf{2937}}}, ANode{ANode{ALeaf{184}, ALeaf{2232}}, ANode{ALeaf{1208}, ALeaf{3961}}}}}}, ANode{ANode{ANode{ANode{ANode{ALeaf{65623}, ALeaf{1400}}, ANode{ALeaf{376}, ALeaf{262168}}}, ANode{ANode{ALeaf{90935}, ALeaf{1912}}, ANode{ALeaf{888}, ALeaf{3321}}}}, ANode{ANode{ANode{ALeaf{73975}, ALeaf{1656}}, ANode{ALeaf{632}, ALeaf{2809}}}, ANode{ANode{ALeaf{120}, ALeaf{2168}}, ANode{ALeaf{1144}, ALeaf{3833}}}}}, ANode{ANode{ANode{ANode{ALeaf{65687}, ALeaf{1528}}, ANode{ALeaf{504}, ALeaf{2553}}}, ANode{ANode{ALeaf{99895}, ALeaf{2040}}, ANode{ALeaf{1016}, ALeaf{3577}}}}, ANode{ANode{ANode{ALeaf{82359}, ALeaf{1784}}, ANode{ALeaf{760}, ALeaf{3065}}}, ANode{ANode{ALeaf{248}, ALeaf{2296}}, ANode{ALeaf{1272}, ALeaf{4089}}}}}}}}}}}, Huf{ANode{ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{30}}, ANode{ALeaf{0}, ALeaf{0}}}}, ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}}, ANode{ANode{ANode{ANode{ANode{ANode{ANode{ANode{ANode{ALeaf{0}, ALeaf{1}}, ANode{ALeaf{2}, ALeaf{3}}}, ANode{ANode{ALeaf{4}, ALeaf{5}}, ANode{ALeaf{6}, ALeaf{7}}}}, ANode{ANode{ANode{ALeaf{8}, ALeaf{9}}, ANode{ALeaf{10}, ALeaf{11}}}, ANode{ANode{ALeaf{12}, ALeaf{13}}, ANode{ALeaf{14}, ALeaf{15}}}}}, ANode{ANode{ANode{ANode{ALeaf{16}, ALeaf{17}}, ANode{ALeaf{18}, ALeaf{19}}}, ANode{ANode{ALeaf{20}, ALeaf{21}}, ANode{ALeaf{22}, ALeaf{23}}}}, ANode{ANode{ANode{ALeaf{24}, ALeaf{25}}, ANode{ALeaf{26}, ALeaf{27}}}, ANode{ANode{ALeaf{28}, ALeaf{29}}, ANode{ALeaf{0}, ALeaf{0}}}}}}, ANode{ANode{ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}, ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}}, ANode{ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}, ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}}}}, ANode{ANode{ANode{ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}, ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}}, ANode{ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}, ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}}}, ANode{ANode{ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}, ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}}, ANode{ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}, ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}}}}}, ANode{ANode{ANode{ANode{ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}, ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}}, ANode{ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}, ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}}}, ANode{ANode{ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}, ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}}, ANode{ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}, ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}}}}, ANode{ANode{ANode{ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}, ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}}, ANode{ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}, ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}}}, ANode{ANode{ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}, ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}}, ANode{ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}, ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}}}}}}, ANode{ANode{ANode{ANode{ANode{ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}, ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}}, ANode{ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}, ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}}}, ANode{ANode{ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}, ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}}, ANode{ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}, ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}}}}, ANode{ANode{ANode{ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}, ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}}, ANode{ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}, ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}}}, ANode{ANode{ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}, ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}}, ANode{ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}, ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}}}}}, ANode{ANode{ANode{ANode{ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}, ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}}, ANode{ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}, ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}}}, ANode{ANode{ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}, ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}}, ANode{ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}, ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}}}}, ANode{ANode{ANode{ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}, ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}}, ANode{ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}, ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}}}, ANode{ANode{ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}, ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}}, ANode{ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}, ANode{ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}, ANode{ANode{ALeaf{0}, ALeaf{0}}, ANode{ALeaf{0}, ALeaf{0}}}}}}}}}}, ANode{ANode{ANode{ANode{ANode{ANode{ANode{ANode{ALeaf{21}, ALeaf{7344149}}, ANode{ALeaf{3146005}, ALeaf{11599893}}}, ANode{ANode{ALeaf{1048661}, ALeaf{9453589}}, ANode{ALeaf{5243925}, ALeaf{13893653}}}}, ANode{ANode{ANode{ALeaf{53}, ALeaf{8396821}}, ANode{ALeaf{4194837}, ALeaf{12714005}}}, ANode{ANode{ALeaf{2097301}, ALeaf{10518549}}, ANode{ALeaf{6293525}, ALeaf{2147483648}}}}}, ANode{ANode{ANode{ANode{ALeaf{37}, ALeaf{7346197}}, ANode{ALeaf{3146133}, ALeaf{11632661}}}, ANode{ANode{ALeaf{1048693}, ALeaf{9461781}}, ANode{ALeaf{5244437}, ALeaf{14024725}}}}, ANode{ANode{ANode{ALeaf{69}, ALeaf{8400917}}, ANode{ALeaf{4195093}, ALeaf{12779541}}}, ANode{ANode{ALeaf{2097365}, ALeaf{10534933}}, ANode{ALeaf{6294549}, ALeaf{2147483648}}}}}}, ANode{ANode{ANode{ANode{ANode{ALeaf{21}, ALeaf{7344149}}, ANode{ALeaf{3146005}, ALeaf{11599893}}}, ANode{ANode{ALeaf{1048661}, ALeaf{9453589}}, ANode{ALeaf{5243925}, ALeaf{13893653}}}}, ANode{ANode{ANode{ALeaf{53}, ALeaf{8396821}}, ANode{ALeaf{4194837}, ALeaf{12714005}}}, ANode{ANode{ALeaf{2097301}, ALeaf{10518549}}, ANode{ALeaf{6293525}, ALeaf{2147483648}}}}}, ANode{ANode{ANode{ANode{ALeaf{37}, ALeaf{7346197}}, ANode{ALeaf{3146133}, ALeaf{11632661}}}, ANode{ANode{ALeaf{1048693}, ALeaf{9461781}}, ANode{ALeaf{5244437}, ALeaf{14024725}}}}, ANode{ANode{ANode{ALeaf{69}, ALeaf{8400917}}, ANode{ALeaf{4195093}, ALeaf{12779541}}}, ANode{ANode{ALeaf{2097365}, ALeaf{10534933}}, ANode{ALeaf{6294549}, ALeaf{2147483648}}}}}}}, ANode{ANode{ANode{ANode{ANode{ANode{ALeaf{21}, ALeaf{7344149}}, ANode{ALeaf{3146005}, ALeaf{11599893}}}, ANode{ANode{ALeaf{1048661}, ALeaf{9453589}}, ANode{ALeaf{5243925}, ALeaf{13893653}}}}, ANode{ANode{ANode{ALeaf{53}, ALeaf{8396821}}, ANode{ALeaf{4194837}, ALeaf{12714005}}}, ANode{ANode{ALeaf{2097301}, ALeaf{10518549}}, ANode{ALeaf{6293525}, ALeaf{2147483648}}}}}, ANode{ANode{ANode{ANode{ALeaf{37}, ALeaf{7346197}}, ANode{ALeaf{3146133}, ALeaf{11632661}}}, ANode{ANode{ALeaf{1048693}, ALeaf{9461781}}, ANode{ALeaf{5244437}, ALeaf{14024725}}}}, ANode{ANode{ANode{ALeaf{69}, ALeaf{8400917}}, ANode{ALeaf{4195093}, ALeaf{12779541}}}, ANode{ANode{ALeaf{2097365}, ALeaf{10534933}}, ANode{ALeaf{6294549}, ALeaf{2147483648}}}}}}, ANode{ANode{ANode{ANode{ANode{ALeaf{21}, ALeaf{7344149}}, ANode{ALeaf{3146005}, ALeaf{11599893}}}, ANode{ANode{ALeaf{1048661}, ALeaf{9453589}}, ANode{ALeaf{5243925}, ALeaf{13893653}}}}, ANode{ANode{ANode{ALeaf{53}, ALeaf{8396821}}, ANode{ALeaf{4194837}, ALeaf{12714005}}}, ANode{ANode{ALeaf{2097301}, ALeaf{10518549}}, ANode{ALeaf{6293525}, ALeaf{2147483648}}}}}, ANode{ANode{ANode{ANode{ALeaf{37}, ALeaf{7346197}}, ANode{ALeaf{3146133}, ALeaf{11632661}}}, ANode{ANode{ALeaf{1048693}, ALeaf{9461781}}, ANode{ALeaf{5244437}, ALeaf{14024725}}}}, ANode{ANode{ANode{ALeaf{69}, ALeaf{8400917}}, ANode{ALeaf{4195093}, ALeaf{12779541}}}, ANode{ANode{ALeaf{2097365}, ALeaf{10534933}}, ANode{ALeaf{6294549}, ALeaf{2147483648}}}}}}}}, ANode{ANode{ANode{ANode{ANode{ANode{ANode{ALeaf{21}, ALeaf{7344149}}, ANode{ALeaf{3146005}, ALeaf{11599893}}}, ANode{ANode{ALeaf{1048661}, ALeaf{9453589}}, ANode{ALeaf{5243925}, ALeaf{13893653}}}}, ANode{ANode{ANode{ALeaf{53}, ALeaf{8396821}}, ANode{ALeaf{4194837}, ALeaf{12714005}}}, ANode{ANode{ALeaf{2097301}, ALeaf{10518549}}, ANode{ALeaf{6293525}, ALeaf{2147483648}}}}}, ANode{ANode{ANode{ANode{ALeaf{37}, ALeaf{7346197}}, ANode{ALeaf{3146133}, ALeaf{11632661}}}, ANode{ANode{ALeaf{1048693}, ALeaf{9461781}}, ANode{ALeaf{5244437}, ALeaf{14024725}}}}, ANode{ANode{ANode{ALeaf{69}, ALeaf{8400917}}, ANode{ALeaf{4195093}, ALeaf{12779541}}}, ANode{ANode{ALeaf{2097365}, ALeaf{10534933}}, ANode{ALeaf{6294549}, ALeaf{2147483648}}}}}}, ANode{ANode{ANode{ANode{ANode{ALeaf{21}, ALeaf{7344149}}, ANode{ALeaf{3146005}, ALeaf{11599893}}}, ANode{ANode{ALeaf{1048661}, ALeaf{9453589}}, ANode{ALeaf{5243925}, ALeaf{13893653}}}}, ANode{ANode{ANode{ALeaf{53}, ALeaf{8396821}}, ANode{ALeaf{4194837}, ALeaf{12714005}}}, ANode{ANode{ALeaf{2097301}, ALeaf{10518549}}, ANode{ALeaf{6293525}, ALeaf{2147483648}}}}}, ANode{ANode{ANode{ANode{ALeaf{37}, ALeaf{7346197}}, ANode{ALeaf{3146133}, ALeaf{11632661}}}, ANode{ANode{ALeaf{1048693}, ALeaf{9461781}}, ANode{ALeaf{5244437}, ALeaf{14024725}}}}, ANode{ANode{ANode{ALeaf{69}, ALeaf{8400917}}, ANode{ALeaf{4195093}, ALeaf{12779541}}}, ANode{ANode{ALeaf{2097365}, ALeaf{10534933}}, ANode{ALeaf{6294549}, ALeaf{2147483648}}}}}}}, ANode{ANode{ANode{ANode{ANode{ANode{ALeaf{21}, ALeaf{7344149}}, ANode{ALeaf{3146005}, ALeaf{11599893}}}, ANode{ANode{ALeaf{1048661}, ALeaf{9453589}}, ANode{ALeaf{5243925}, ALeaf{13893653}}}}, ANode{ANode{ANode{ALeaf{53}, ALeaf{8396821}}, ANode{ALeaf{4194837}, ALeaf{12714005}}}, ANode{ANode{ALeaf{2097301}, ALeaf{10518549}}, ANode{ALeaf{6293525}, ALeaf{2147483648}}}}}, ANode{ANode{ANode{ANode{ALeaf{37}, ALeaf{7346197}}, ANode{ALeaf{3146133}, ALeaf{11632661}}}, ANode{ANode{ALeaf{1048693}, ALeaf{9461781}}, ANode{ALeaf{5244437}, ALeaf{14024725}}}}, ANode{ANode{ANode{ALeaf{69}, ALeaf{8400917}}, ANode{ALeaf{4195093}, ALeaf{12779541}}}, ANode{ANode{ALeaf{2097365}, ALeaf{10534933}}, ANode{ALeaf{6294549}, ALeaf{2147483648}}}}}}, ANode{ANode{ANode{ANode{ANode{ALeaf{21}, ALeaf{7344149}}, ANode{ALeaf{3146005}, ALeaf{11599893}}}, ANode{ANode{ALeaf{1048661}, ALeaf{9453589}}, ANode{ALeaf{5243925}, ALeaf{13893653}}}}, ANode{ANode{ANode{ALeaf{53}, ALeaf{8396821}}, ANode{ALeaf{4194837}, ALeaf{12714005}}}, ANode{ANode{ALeaf{2097301}, ALeaf{10518549}}, ANode{ALeaf{6293525}, ALeaf{2147483648}}}}}, ANode{ANode{ANode{ANode{ALeaf{37}, ALeaf{7346197}}, ANode{ALeaf{3146133}, ALeaf{11632661}}}, ANode{ANode{ALeaf{1048693}, ALeaf{9461781}}, ANode{ALeaf{5244437}, ALeaf{14024725}}}}, ANode{ANode{ANode{ALeaf{69}, ALeaf{8400917}}, ANode{ALeaf{4195093}, ALeaf{12779541}}}, ANode{ANode{ALeaf{2097365}, ALeaf{10534933}}, ANode{ALeaf{6294549}, ALeaf{2147483648}}}}}}}}}}}

# the decoder on a rich table: a fast entry gives the payload and the
# length; the canonical walk's symbol is mapped by rich
def hr_fast(br: Br, cnt: Array<U32>, sym: Array<U32>, fast: Array<U32>, +v: U32) -> Hd:
  match br:
    case Br{a, pos, n, buf, bits}:
      +len = (v .&. 15 : U32)
      Hd{Br{a, pos, n, U32.shrn(buf, U32.to_nat(len)), (bits - len : U32)}, Huf{cnt, sym, fast}, (v >> 4n : U32)}

def hr_walk(d: Hd, +dist: Bool) -> Hd:
  match d:
    case Hd{br, h, sym}:
      Hd{br, h, rich(dist, sym)}

def hr_run(fast: Array<U32>, br: Br, cnt: Array<U32>, sym: Array<U32>, +dist: Bool, +v: U32, hit: Bool) -> Hd:
  match hit:
    case True{}:
      hr_fast(br, cnt, sym, fast, v)
    case False{}:
      hr_walk(huf_walk(br, Huf{cnt, sym, fast}), dist)

def hr_pick(r: Array<U32> & U32, br: Br, cnt: Array<U32>, sym: Array<U32>, +dist: Bool) -> Hd:
  (fast, v) = r
  +vv = v
  hr_run(fast, br, cnt, sym, dist, vv, U32.is_eq((vv >> 31n : U32), 0))

def hr_at(br: Br, h: Huf, +dist: Bool) -> Hd:
  match br, h:
    case Br{a, pos, n, buf, bits}, Huf{cnt, sym, fast}:
      +b = buf
      hr_pick(Array.get(U32, fast, b), Br{a, pos, n, b, bits}, cnt, sym, dist)

def huf_rdec(br: Br, h: Huf, +dist: Bool) -> Hd:
  hr_at(br_ready(br, 15), h, dist)

def inf_put_got(r: Array<U32> & U32, +pos: U32, +b: U32) -> Array<U32>:
  (out, old) = r
  Array.set(U32, out, (pos >> 2n : U32), (old .|. U32.shln(b, U32.to_nat(((pos .&. 3) << 3n : U32))) : U32))

def inf_put(out: Array<U32>, +pos: U32, +b: U32) -> Array<U32>:
  inf_put_got(Array.get(U32, out, (pos >> 2n : U32)), pos, b)

def inf_word_split(out: Array<U32>, +q: U32, +v: U32, +sh: U32, split: Bool) -> Array<U32>:
  match split:
    case True{}:
      Array.set(U32, out, (q + 1 : U32), U32.shrn(v, U32.to_nat((32 - sh : U32))))
    case False{}:
      out

def inf_word_got(r: Array<U32> & U32, +pos: U32, +q: U32, +sh: U32, +v: U32) -> Array<U32>:
  (out, old) = r
  inf_word_split(Array.set(U32, out, q, (old .|. U32.shln(v, U32.to_nat(sh)) : U32)), q, v, sh, U32.is_ne(sh, 0))

def inf_word(out: Array<U32>, +pos: U32, +v: U32) -> Array<U32>:
  +q = (pos >> 2n : U32)
  +sh = ((pos .&. 3) << 3n : U32)
  inf_word_got(Array.get(U32, out, q), pos, q, sh, v)

def stored_put(r: Array<U32> & U32, +pos: U32, +n: U32, out: Array<U32>, +cap: U32, +at: U32, last: Bool) -> Inf:
  (a, b) = r
  Inf{Br{a, (pos + 1 : U32), n, 0, 0}, inf_put(out, at, b), cap, (at + 1 : U32), last}

def stored_byte(br: Br, out: Array<U32>, +cap: U32, +pos: U32, last: Bool) -> Inf:
  match br:
    case Br{a, p, n, buf, cnt}:
      +pp = p
      stored_put(Words.byte_at(a, pp), pp, n, out, cap, pos, last)

def stored_copy(n: Nat, st: Inf) -> Inf:
  match n, st:
    case 0n, r:
      r
    case 1n+p, Inf{br, out, cap, pos, last}:
      stored_copy(p, stored_byte(br, out, cap, pos, last))

def stored_word(r: Array<U32> & U32, +pos: U32, +n: U32, out: Array<U32>, +cap: U32, +at: U32, last: Bool) -> Inf:
  (a, v) = r
  Inf{Br{a, (pos + 4 : U32), n, 0, 0}, inf_word(out, at, v), cap, (at + 4 : U32), last}

def stored_word_at(br: Br, out: Array<U32>, +cap: U32, +at: U32, last: Bool) -> Inf:
  match br:
    case Br{a, pos, n, buf, cnt}:
      +p = pos
      stored_word(Words.le32_at(a, p), p, n, out, cap, at, last)

def stored_words(n: Nat, st: Inf) -> Inf:
  match n, st:
    case 0n, r:
      r
    case 1n+p, Inf{br, out, cap, pos, last}:
      stored_words(p, stored_word_at(br, out, cap, pos, last))

def stored_tail(st: Inf, +len: U32) -> Inf:
  stored_copy(U32.to_nat((len .&. 3 : U32)), st)

def stored_room(oc: Array<U32> & U32, br: Br, +pos: U32, +len: U32, last: Bool) -> Inf:
  (out, cap) = oc
  stored_tail(stored_words(U32.to_nat((len >> 2n : U32)), Inf{br, out, cap, pos, last}), len)

def stored_nlen(r: Br & U32, out: Array<U32>, +cap: U32, +pos: U32, +len: U32, last: Bool) -> Inf:
  (br, nlen) = r
  stored_room((out, cap), br, pos, len, last)

def stored_len(r: Br & U32, out: Array<U32>, +cap: U32, +pos: U32, last: Bool) -> Inf:
  (br, len) = r
  +l = len
  stored_nlen(br_bitsx(16n, br), out, cap, pos, l, last)

def stored_block(st: Inf) -> Inf:
  match st:
    case Inf{br, out, cap, pos, last}:
      stored_len(br_bitsx(16n, br_align(br)), out, cap, pos, last)

# Huffman block
# -------------
# one symbol at a time until 256; the record carries the tables and the
# done flag

type Cd is Type:
  Cd{st: Inf, hs: Hs, done: Bool}

type Cp is Type:
  Cp{out: Array<U32>}

def copy_put(r: Array<U32> & U32, +pos: U32) -> Cp:
  (out, b) = r
  Cp{inf_put(out, pos, b)}

def copy_word(r: Array<U32> & U32, +pos: U32) -> Cp:
  (out, v) = r
  Cp{inf_word(out, pos, v)}

# n bytes from dist back, one at a time (an overlap repeats the run)
def copy_loop(n: Nat, st: Cp, +pos: U32, +dist: U32) -> Cp:
  match n, st:
    case 0n, r:
      r
    case 1n+p, Cp{out}:
      copy_loop(p, copy_put(Words.byte_at(out, (pos - dist : U32)), pos), (pos + 1 : U32), dist)

def copy_words(n: Nat, st: Cp, +pos: U32, +dist: U32) -> Cp:
  match n, st:
    case 0n, r:
      r
    case 1n+p, Cp{out}:
      copy_words(p, copy_word(Words.le32_at(out, (pos - dist : U32)), pos), (pos + 4 : U32), dist)

def copy_wide(+len: U32, out: Array<U32>, +pos: U32, +dist: U32) -> Cp:
  copy_loop(U32.to_nat((len .&. 3 : U32)), copy_words(U32.to_nat((len >> 2n : U32)), Cp{out}, pos, dist), (pos + (len .&. 4294967292 : U32) : U32), dist)

def copy_pick(+len: U32, out: Array<U32>, +pos: U32, +dist: U32, wide: Bool) -> Cp:
  match wide:
    case True{}:
      copy_wide(len, out, pos, dist)
    case False{}:
      copy_loop(U32.to_nat(len), Cp{out}, pos, dist)

def cp_out(st: Cp) -> Array<U32>:
  match st:
    case Cp{out}:
      out

def copy_room(oc: Array<U32> & U32, br: Br, lit: Huf, dst: Huf, +pos: U32, +len: U32, +dist: U32, last: Bool) -> Cd:
  (out, cap) = oc
  Cd{Inf{br, cp_out(copy_pick(len, out, pos, dist, U32.is_ge(dist, 4) && U32.is_ge(len, 4))), cap, (pos + len : U32), last}, Hs{lit, dst}, False{}}

def emit_copy(br: Br, lit: Huf, dst: Huf, out: Array<U32>, +cap: U32, +pos: U32, +len: U32, +dist: U32, last: Bool) -> Cd:
  copy_room((out, cap), br, lit, dst, pos, len, dist, last)

def dist_fin(r: Br & U32, lit: Huf, dst: Huf, out: Array<U32>, +cap: U32, +pos: U32, +len: U32, +dbase: U32, last: Bool) -> Cd:
  (br, extra) = r
  emit_copy(br, lit, dst, out, cap, pos, len, (dbase + extra : U32), last)

def dist_sym(d: Hd, lit: Huf, out: Array<U32>, +cap: U32, +pos: U32, +len: U32, last: Bool) -> Cd:
  match d:
    case Hd{br, dst, sym}:
      +c = sym
      dist_fin(br_bits(U32.to_nat((c >> 16n : U32)), br), lit, dst, out, cap, pos, len, (c .&. 65535 : U32), last)

def len_fin(r: Br & U32, lit: Huf, dst: Huf, out: Array<U32>, +cap: U32, +pos: U32, +lbase: U32, last: Bool) -> Cd:
  (br, extra) = r
  dist_sym(huf_rdec(br, dst, True{}), lit, out, cap, pos, (lbase + extra : U32), last)

def len_sym(br: Br, lit: Huf, dst: Huf, out: Array<U32>, +cap: U32, +pos: U32, +sym: U32, last: Bool) -> Cd:
  +c = sym
  len_fin(br_bits(U32.to_nat(((c >> 9n) .&. 7 : U32)), br), lit, dst, out, cap, pos, (c .&. 511 : U32), last)


def lit_put(oc: Array<U32> & U32, br: Br, lit: Huf, dst: Huf, +pos: U32, +sym: U32, last: Bool) -> Cd:
  (out, cap) = oc
  Cd{Inf{br, inf_put(out, pos, sym), cap, (pos + 1 : U32), last}, Hs{lit, dst}, False{}}

# a literal below 256, the end of block at 256, a length above
def sym_run(lit_: Bool, eob: Bool, br: Br, lit: Huf, dst: Huf, out: Array<U32>, +cap: U32, +pos: U32, +sym: U32, last: Bool) -> Cd:
  match lit_, eob:
    case True{}, k:
      lit_put((out, cap), br, lit, dst, pos, sym, last)
    case False{}, True{}:
      Cd{Inf{br, out, cap, pos, last}, Hs{lit, dst}, True{}}
    case False{}, False{}:
      len_sym(br, lit, dst, out, cap, pos, sym, last)

def sym_step(d: Hd, dst: Huf, out: Array<U32>, +cap: U32, +pos: U32, last: Bool) -> Cd:
  match d:
    case Hd{br, lit, sym}:
      +v = sym
      sym_run(U32.is_lt(v, 256), U32.is_eq(v, 256), br, lit, dst, out, cap, pos, v, last)

def code_step(st: Inf, hs: Hs) -> Cd:
  match st, hs:
    case Inf{br, out, cap, pos, last}, Hs{lit, dst}:
      sym_step(huf_rdec(br, lit, False{}), dst, out, cap, pos, last)

def codes(n: Nat, st: Cd) -> Cd:
  match n, st:
    case 0n, r:
      r
    case 1n+p, Cd{st, hs, done}:
      match done:
        case True{}:
          Cd{st, hs, True{}}
        case False{}:
          codes(p, code_step(st, hs))

def cd_inf(st: Cd) -> Inf:
  match st:
    case Cd{st, hs, done}:
      st

# Checked steps
# -------------
# code_step with the stream's checks (the fast loop's steps, fast.bend; the
# reference code_step above is the one pgzip's paired planes follow): a
# length's payload is below 2^14 and a distance's below 2^20 (rich_of),
# length code 284 (payload bit 13) has extra bits below 31, and a distance
# is at most pos - mb (mb, the last parameter: the window position the
# stream's own output starts at; 0 for a raw stream, a gzip member's start
# for gzip-frame's reader, so no copy reaches into an earlier member). An
# invalid stream stops the block's loop (done) with cap 0, which no slice
# runs with (window.bend).
def bad(br: Br, out: Array<U32>, +pos: U32, lit: Huf, dst: Huf, last: Bool) -> Cd:
  Cd{Inf{br, out, 0, pos, last}, Hs{lit, dst}, True{}}

def dist_okc(ok: Bool, br: Br, lit: Huf, dst: Huf, out: Array<U32>, +cap: U32, +pos: U32, +len: U32, +dist: U32, last: Bool) -> Cd:
  match ok:
    case True{}:
      emit_copy(br, lit, dst, out, cap, pos, len, dist, last)
    case False{}:
      bad(br, out, pos, lit, dst, last)

def dist_finc(r: Br & U32, lit: Huf, dst: Huf, out: Array<U32>, +cap: U32, +pos: U32, +len: U32, +dbase: U32, last: Bool, +mb: U32) -> Cd:
  (br, extra) = r
  +d = (dbase + extra : U32)
  dist_okc(U32.is_le((d + mb : U32), pos), br, lit, dst, out, cap, pos, len, d, last)

def dist_codec(ok: Bool, br: Br, lit: Huf, dst: Huf, out: Array<U32>, +cap: U32, +pos: U32, +len: U32, +c: U32, last: Bool, +mb: U32) -> Cd:
  match ok:
    case True{}:
      dist_finc(br_bits(U32.to_nat((c >> 16n : U32)), br), lit, dst, out, cap, pos, len, (c .&. 65535 : U32), last, mb)
    case False{}:
      bad(br, out, pos, lit, dst, last)

def dist_symc(d: Hd, lit: Huf, out: Array<U32>, +cap: U32, +pos: U32, +len: U32, last: Bool, +mb: U32) -> Cd:
  match d:
    case Hd{br, dst, sym}:
      +c = sym
      dist_codec(U32.is_lt(c, 1048576), br, lit, dst, out, cap, pos, len, c, last, mb)

def len_okc(ok: Bool, br: Br, lit: Huf, dst: Huf, out: Array<U32>, +cap: U32, +pos: U32, +len: U32, last: Bool, +mb: U32) -> Cd:
  match ok:
    case True{}:
      dist_symc(huf_rdec(br, dst, True{}), lit, out, cap, pos, len, last, mb)
    case False{}:
      bad(br, out, pos, lit, dst, last)

def len_finc(r: Br & U32, lit: Huf, dst: Huf, out: Array<U32>, +cap: U32, +pos: U32, +lbase: U32, +c: U32, last: Bool, +mb: U32) -> Cd:
  match r:
    case (br, +extra):
      len_okc(Bool.or(U32.is_lt(c, 8192), U32.is_lt(extra, 31)), br, lit, dst, out, cap, pos, (lbase + extra : U32), last, mb)

def len_symc(ok: Bool, br: Br, lit: Huf, dst: Huf, out: Array<U32>, +cap: U32, +pos: U32, +sym: U32, last: Bool, +mb: U32) -> Cd:
  match ok:
    case True{}:
      +c = sym
      len_finc(br_bits(U32.to_nat(((c >> 9n) .&. 7 : U32)), br), lit, dst, out, cap, pos, (c .&. 511 : U32), c, last, mb)
    case False{}:
      bad(br, out, pos, lit, dst, last)

def sym_runc(lit_: Bool, eob: Bool, br: Br, lit: Huf, dst: Huf, out: Array<U32>, +cap: U32, +pos: U32, +sym: U32, last: Bool, +mb: U32) -> Cd:
  match lit_, eob:
    case True{}, k:
      lit_put((out, cap), br, lit, dst, pos, sym, last)
    case False{}, True{}:
      Cd{Inf{br, out, cap, pos, last}, Hs{lit, dst}, True{}}
    case False{}, False{}:
      len_symc(U32.is_lt(sym, 16384), br, lit, dst, out, cap, pos, sym, last, mb)

def sym_stepc(d: Hd, dst: Huf, out: Array<U32>, +cap: U32, +pos: U32, last: Bool, +mb: U32) -> Cd:
  match d:
    case Hd{br, lit, sym}:
      +v = sym
      sym_runc(U32.is_lt(v, 256), U32.is_eq(v, 256), br, lit, dst, out, cap, pos, v, last, mb)

def code_stepc(st: Inf, hs: Hs, +mb: U32) -> Cd:
  match st, hs:
    case Inf{br, out, cap, pos, last}, Hs{lit, dst}:
      sym_stepc(huf_rdec(br, lit, False{}), dst, out, cap, pos, last, mb)

# cap bounds the symbols: every symbol but the end of block writes a byte,
# so the output's capacity (plus slack) is enough
def huff_block(st: Inf, hs: Hs, +cap: U32) -> Inf:
  cd_inf(codes(U32.to_nat((cap + 1024 : U32)), Cd{st, hs, False{}}))

# Dynamic block
# -------------
# HLIT+257 literal lengths and HDIST+1 distance lengths, themselves coded
# by a table of HCLEN+4 code-length lengths

type Dy is Type:
  Dy{br: Br, lens: Array<U32>, i: U32, n: U32, prev: U32}

# the code-length lengths, in cl_order
def cl_put(r: Br & U32, lens: Array<U32>, +i: U32) -> Dy:
  (br, l) = r
  Dy{br, Array.set(U32, lens, cl_order(i), l), (i + 1 : U32), 0, 0}

def cl_lens(n: Nat, st: Dy) -> Dy:
  match n, st:
    case 0n, r:
      r
    case 1n+p, Dy{br, lens, i, k, prev}:
      cl_lens(p, cl_put(br_bits(3n, br), lens, i))

# fill v into lens[i..i+n)
def rep_fill(n: Nat, lens: Array<U32>, +i: U32, +v: U32) -> Array<U32>:
  match n:
    case 0n:
      lens
    case 1n+p:
      rep_fill(p, Array.set(U32, lens, i, v), (i + 1 : U32), v)

# a code-length symbol: 0-15 a length, 16 repeats prev 3-6 times, 17
# gives 3-10 zeros, 18 11-138 zeros
def rl_put(r: Br & U32, lens: Array<U32>, +i: U32, +n: U32, +v: U32, +base: U32) -> Dy:
  (br, extra) = r
  +count = (base + extra : U32)
  Dy{br, rep_fill(U32.to_nat(count), lens, i, v), (i + count : U32), n, v}

def rl_run(len_: Bool, rep: Bool, z3: Bool, br: Br, lens: Array<U32>, +i: U32, +n: U32, +prev: U32, +sym: U32) -> Dy:
  match len_, rep, z3:
    case True{}, k1, k2:
      Dy{br, Array.set(U32, lens, i, sym), (i + 1 : U32), n, sym}
    case False{}, True{}, k2:
      rl_put(br_bits(2n, br), lens, i, n, prev, 3)
    case False{}, False{}, True{}:
      rl_put(br_bits(3n, br), lens, i, n, 0, 3)
    case False{}, False{}, False{}:
      rl_put(br_bits(7n, br), lens, i, n, 0, 11)

# the lengths being read with their table
type Dl is Type:
  Dl{dy: Dy, h: Huf, more: Bool}

def dl_of(st: Dy, h: Huf) -> Dl:
  match st:
    case Dy{br, lens, i, n, prev}:
      +ii = i
      +nn = n
      Dl{Dy{br, lens, ii, nn, prev}, h, U32.is_lt(ii, nn)}

def rl_sym(d: Hd, lens: Array<U32>, +i: U32, +n: U32, +prev: U32) -> Dl:
  match d:
    case Hd{br, h, sym}:
      +v = sym
      dl_of(rl_run(U32.is_lt(v, 16), U32.is_eq(v, 16), U32.is_eq(v, 17), br, lens, i, n, prev, v), h)

def rl_step(st: Dy, h: Huf) -> Dl:
  match st:
    case Dy{br, lens, i, n, prev}:
      rl_sym(huf_decode(br, h), lens, i, n, prev)

def rl_loop(fuel: Nat, st: Dl) -> Dl:
  match fuel, st:
    case 0n, r:
      r
    case 1n+p, Dl{dy, h, more}:
      match more:
        case False{}:
          Dl{dy, h, False{}}
        case True{}:
          rl_loop(p, rl_step(dy, h))

# The window decoder's checked loop (window.bend's wd_cl): rl_loop with
# every symbol checked to be a code-length symbol (below 19: the canonical
# walk's miss, 287, is an incomplete code's unused pattern). A symbol that
# is none stops the loop with i past n, which the window rejects as it
# rejects a repeat past the end (it asks i == n)
def rl_ok(ok: Bool, br: Br, h: Huf, lens: Array<U32>, +i: U32, +n: U32, +prev: U32, +v: U32) -> Dl:
  match ok:
    case True{}:
      dl_of(rl_run(U32.is_lt(v, 16), U32.is_eq(v, 16), U32.is_eq(v, 17), br, lens, i, n, prev, v), h)
    case False{}:
      Dl{Dy{br, lens, (n + 1 : U32), n, prev}, h, False{}}

def rl_symc(d: Hd, lens: Array<U32>, +i: U32, +n: U32, +prev: U32) -> Dl:
  match d:
    case Hd{br, h, sym}:
      +v = sym
      rl_ok(U32.is_lt(v, 19), br, h, lens, i, n, prev, v)

def rl_stepc(st: Dy, h: Huf) -> Dl:
  match st:
    case Dy{br, lens, i, n, prev}:
      rl_symc(huf_decode(br, h), lens, i, n, prev)

def rl_loopc(fuel: Nat, st: Dl) -> Dl:
  match fuel, st:
    case 0n, r:
      r
    case 1n+p, Dl{dy, h, more}:
      match more:
        case False{}:
          Dl{dy, h, False{}}
        case True{}:
          rl_loopc(p, rl_stepc(dy, h))

# A usable code (SPEC.bend's code_ok, for the window decoder): the n code
# lengths of lens from 0 on each at most 15, and their Kraft sum (2^(15 - l)
# a used length l) at most 2^15
type Ko is Type:
  Ko{lens: Array<U32>, kr: U32, ok: Bool}

def ko_term(+l: U32) -> U32:
  pick(U32.is_eq(l, 0), 0, U32.shrn(32768, U32.to_nat(l)))

def ko_at(r: Array<U32> & U32, +kr: U32, ok: Bool) -> Ko:
  (lens, l) = r
  +ll = l
  Ko{lens, (kr + ko_term(ll) : U32), ok && U32.is_le(ll, 15)}

def ko_loop(n: Nat, st: Ko, +i: U32) -> Ko:
  match n, st:
    case 0n, r:
      r
    case 1n+p, Ko{lens, kr, ok}:
      ko_loop(p, ko_at(Array.get(U32, lens, i), kr, ok), (i + 1 : U32))

def ko_end(st: Ko) -> Array<U32> & Bool:
  match st:
    case Ko{lens, kr, ok}:
      +k = kr
      (lens, ok && U32.is_le(k, 32768))

def code_ok(lens: Array<U32>, +n: U32) -> Array<U32> & Bool:
  ko_end(ko_loop(U32.to_nat(n), Ko{lens, 0, True{}}, 0))

def dy_pair(dy: Dy) -> Br & Array<U32>:
  match dy:
    case Dy{br, lens, i, n, prev}:
      (br, lens)

def dy_lens(st: Dl) -> Br & Array<U32>:
  match st:
    case Dl{dy, h, more}:
      dy_pair(dy)

# lens[off..off+n) copied into dst[0..n)
type Sp is Type:
  Sp{src: Array<U32>, dst: Array<U32>}

def sp_put(r: Array<U32> & U32, dst: Array<U32>, +i: U32) -> Sp:
  (src, v) = r
  Sp{src, Array.set(U32, dst, i, v)}

def sp_loop(n: Nat, st: Sp, +i: U32, +off: U32) -> Sp:
  match n, st:
    case 0n, r:
      r
    case 1n+p, Sp{src, dst}:
      sp_loop(p, sp_put(Array.get(U32, src, (off + i : U32)), dst, i), (i + 1 : U32), off)

def sp_pair(st: Sp) -> Array<U32> & Array<U32>:
  match st:
    case Sp{src, dst}:
      (src, dst)

def split_lens(+n: U32, src: Array<U32>, dst: Array<U32>, +off: U32) -> Array<U32> & Array<U32>:
  sp_pair(sp_loop(U32.to_nat(n), Sp{src, dst}, 0, off))

def dyn_dist(r: Array<U32> & Array<U32>, br: Br, +nlit: U32, +ndist: U32, out: Array<U32>, +cap: U32, +pos: U32, last: Bool) -> Inf:
  (lit_lens, dist_lens) = r
  huff_block(Inf{br, out, cap, pos, last}, Hs{rich_build(lit_lens, nlit, False{}), rich_build(dist_lens, ndist, True{})}, cap)

def dyn_tables(r: Br & Array<U32>, +nlit: U32, +ndist: U32, out: Array<U32>, +cap: U32, +pos: U32, last: Bool) -> Inf:
  (br, lens) = r
  dyn_dist(split_lens(ndist, lens, Array.new(U32, 5n, 0), nlit), br, nlit, ndist, out, cap, pos, last)

def dyn_body(cl: Dy, +nlit: U32, +ndist: U32, out: Array<U32>, +cap: U32, +pos: U32, last: Bool) -> Inf:
  match cl:
    case Dy{br, cl_lens, i, k, prev}:
      +total = (nlit + ndist : U32)
      dyn_tables(dy_lens(rl_loop(U32.to_nat((total + 1 : U32)), Dl{Dy{br, Array.new(U32, 9n, 0), 0, total, 0}, huf_build(cl_lens, 19, KP{}), True{}})), nlit, ndist, out, cap, pos, last)

def dyn_hclen(r: Br & U32, +nlit: U32, +ndist: U32, out: Array<U32>, +cap: U32, +pos: U32, last: Bool) -> Inf:
  (br, hclen) = r
  dyn_body(cl_lens(U32.to_nat((hclen + 4 : U32)), Dy{br, Array.new(U32, 5n, 0), 0, 0, 0}), nlit, ndist, out, cap, pos, last)

def dyn_hdist(r: Br & U32, +nlit: U32, out: Array<U32>, +cap: U32, +pos: U32, last: Bool) -> Inf:
  (br, hdist) = r
  dyn_hclen(br_bits(4n, br), nlit, (hdist + 1 : U32), out, cap, pos, last)

def dyn_hlit(r: Br & U32, out: Array<U32>, +cap: U32, +pos: U32, last: Bool) -> Inf:
  (br, hlit) = r
  dyn_hdist(br_bits(5n, br), (hlit + 257 : U32), out, cap, pos, last)

def dyn_block(st: Inf) -> Inf:
  match st:
    case Inf{br, out, cap, pos, last}:
      dyn_hlit(br_bits(5n, br), out, cap, pos, last)

# Blocks
# ------

# a fixed block: its symbols are bounded by the output's capacity
def huff_fixed(st: Inf) -> Inf:
  match st:
    case Inf{br, out, cap, pos, last}:
      +c = cap
      huff_block(Inf{br, out, c, pos, last}, fixed_rich(), c)

def block_run(stored: Bool, fixed: Bool, st: Inf) -> Inf:
  match stored, fixed:
    case True{}, k:
      stored_block(st)
    case False{}, True{}:
      huff_fixed(st)
    case False{}, False{}:
      dyn_block(st)

def block_head(r: Br & U32, out: Array<U32>, +cap: U32, +pos: U32) -> Inf:
  (br, hd) = r
  +h = hd
  block_run(U32.is_eq((h >> 1n : U32), 0), U32.is_eq((h >> 1n : U32), 1), Inf{br, out, cap, pos, U32.is_eq((h .&. 1 : U32), 1)})

def block(st: Inf) -> Inf:
  match st:
    case Inf{br, out, cap, pos, last}:
      block_head(br_bits(3n, br), out, cap, pos)

def blocks(n: Nat, st: Inf) -> Inf:
  match n, st:
    case 0n, r:
      r
    case 1n+p, Inf{br, out, cap, pos, last}:
      match last:
        case True{}:
          Inf{br, out, cap, pos, True{}}
        case False{}:
          blocks(p, block(Inf{br, out, cap, pos, False{}}))


# Gzip
# ----
# header: 1f 8b 08 FLG mtime(4) xfl os, then extra, name, comment and a
# header crc as FLG says; the final four trailer bytes are ISIZE.

def inf_pack(st: Inf) -> Array<U32> & U32:
  match st:
    case Inf{br, out, cap, pos, last}:
      (out, pos)

# the raw DEFLATE stream at byte pos of the n bytes of a, decoded into a
# fresh packed array of exactly out_n bytes (gzip's ISIZE says how many);
# answers that array and its byte count
def inflate(a: Array<U32>, +pos: U32, +n: U32, +out_n: U32) -> Array<U32> & U32:
  inf_pack(blocks(1n+U32.to_nat(n), Inf{Br{a, pos, n, 0, 0}, Array.new(U32, Words.depth_for(((out_n >> 2n) + 3 : U32)), 0), out_n, 0, False{}}))

# Deflate
# -------
# one dynamic-Huffman block over an LZ77 pass: a hash of three bytes
# remembers the last position seen, and a match of 3 to 258 bytes at
# most 32768 back becomes a length/distance pair. The pass keeps its
# tokens and symbol counts; the counts give Huffman codes of at most 15
# bits, whose lengths go out run-length coded under a 7-bit code

# bit writer over the output sink; more says a byte is ready
type Bw is Type:
  Bw{ob: Words.Sink, buf: U32, cnt: U32, more: Bool}

def bw_flush(n: Nat, st: Bw) -> Bw:
  match n, st:
    case 0n, r:
      r
    case 1n+p, Bw{ob, buf, cnt, more}:
      match more:
        case False{}:
          Bw{ob, buf, cnt, False{}}
        case True{}:
          +b = buf
          +c = (cnt - 8 : U32)
          bw_flush(p, Bw{Words.put_byte(ob, (b .&. 255 : U32)), (b >> 8n : U32), c, U32.is_ge(c, 8)})

# a whole 32-bit word of the stream goes out at once
def bw_word(ob: Words.Sink, +v: U32) -> Words.Sink:
  Words.put_word_at(Words.reserve(ob, 4), v)

def bw_go(ob: Words.Sink, +buf: U32, +cnt: U32, +v: U32, +c2: U32, full: Bool) -> Bw:
  match full:
    case False{}:
      Bw{ob, (buf .|. U32.shln(v, U32.to_nat(cnt)) : U32), c2, False{}}
    case True{}:
      Bw{bw_word(ob, (buf .|. U32.shln(v, U32.to_nat(cnt)) : U32)), U32.shrn(v, U32.to_nat((32 - cnt : U32))), (c2 - 32 : U32), False{}}

# v's low k bits (k <= 32, v below 2^k), least significant first: up to 31
# bits wait in buf, and a full word goes out as one
def bw_put(st: Bw, +v: U32, +k: U32) -> Bw:
  match st:
    case Bw{ob, buf, cnt, more}:
      +c = cnt
      +c2 = (c + k : U32)
      bw_go(ob, buf, c, v, c2, U32.is_ge(c2, 32))

# the whole bytes waiting in buf go out
def bw_drain(st: Bw) -> Bw:
  match st:
    case Bw{ob, buf, cnt, more}:
      +c = cnt
      bw_flush(4n, Bw{ob, buf, c, U32.is_ge(c, 8)})

def rev_bits(n: Nat, +c: U32, +acc: U32) -> U32:
  match n:
    case 0n:
      acc
    case 1n+p:
      rev_bits(p, (c >> 1n : U32), ((acc << 1n) .|. (c .&. 1) : U32))

def bw_last(ob: Words.Sink, +buf: U32, some: Bool) -> Words.Sink:
  match some:
    case True{}:
      Words.put_byte(ob, (buf .&. 255 : U32))
    case False{}:
      ob

def bw_end(st: Bw) -> Words.Sink:
  match st:
    case Bw{ob, buf, cnt, more}:
      +c = cnt
      bw_last(ob, buf, U32.is_gt(c, 0))

def bw_fin(st: Bw) -> Words.Sink:
  bw_end(bw_drain(st))

def base_of(dist: Bool, +c: U32) -> U32:
  match dist:
    case True{}:
      dist_base(c)
    case False{}:
      len_base(c)

def extra_of(dist: Bool, +c: U32) -> U32:
  match dist:
    case True{}:
      dist_extra(c)
    case False{}:
      len_extra(c)

# Tokens
# ------
# a block's tokens, two words each: sym | ex << 9 | eb << 14 | ds << 17
# | db << 22, then the distance's extra bits; a block holds 32768 and
# the run-length coded lengths ride a short list of Tok

type Tok is Data:
  Tok{sym: U32, ex: U32, eb: U32, ds: U32, dx: U32, db: U32}

def bump_put(r: Array<U32> & U32, +i: U32) -> Array<U32>:
  (a, v) = r
  Array.set(U32, a, i, (v + 1 : U32))

def bump(a: Array<U32>, +i: U32) -> Array<U32>:
  bump_put(Array.get(U32, a, i), i)

def tk_w0(+sym: U32, +ex: U32, +eb: U32, +ds: U32, +db: U32) -> U32:
  (sym .|. (ex << 9n) .|. (eb << 14n) .|. (ds << 17n) .|. (db << 22n) : U32)

# Blocks end where the data changes (libdeflate's heuristic): tokens fall
# in ten classes (eight by literal bits, matches shorter or longer than 9);
# every 512 tokens the classes of the last 512 are set against the block's
# before them, and a large shift ends the block, once it covers 10000 bytes
# and 10000 remain. The class totals come from the block's symbol counts,
# so a token costs nothing more; ob keeps the totals at the last check.

# the class totals of the block's symbols so far
type Kc is Type:
  Kc{fl: Array<U32>, t: Array<U32>}

def kc_cls(+b: U32) -> U32:
  pick(U32.is_lt(b, 256), (((b >> 5n) .&. 6) .|. (b .&. 1) : U32), pick(U32.is_lt(b, 263), 8, 9))

def kc_add(r: Array<U32> & U32, fl: Array<U32>, +cls: U32, +f: U32) -> Kc:
  (t, v) = r
  Kc{fl, Array.set(U32, t, cls, (v + f : U32))}

def kc_at(r: Array<U32> & U32, t: Array<U32>, +cls: U32) -> Kc:
  (fl, f) = r
  +ff = f
  kc_add(Array.get(U32, t, cls), fl, cls, ff)

def kc_loop(n: Nat, st: Kc, +b: U32) -> Kc:
  match n, st:
    case 0n, r:
      r
    case 1n+p, Kc{fl, t}:
      kc_loop(p, kc_at(Array.get(U32, fl, b), t, kc_cls(b)), (b + 1 : U32))

# the shift: |old[k] * 512 - new[k] * n_obs| summed over the classes,
# new[k] being t[k] - old[k]
type Sx is Type:
  Sx{ob: Array<U32>, t: Array<U32>, acc: U32}

def sx_new(r: Array<U32> & U32, ob: Array<U32>, +o: U32, +n_obs: U32, +n_new: U32, +acc: U32) -> Sx:
  (t, v) = r
  +e = (o * n_new : U32)
  +a = ((v - o) * n_obs : U32)
  Sx{ob, t, (acc + pick(U32.is_gt(e, a), (e - a : U32), (a - e : U32)) : U32)}

def sx_at(r: Array<U32> & U32, t: Array<U32>, +k: U32, +n_obs: U32, +n_new: U32, +acc: U32) -> Sx:
  (ob, o) = r
  +oo = o
  sx_new(Array.get(U32, t, k), ob, oo, n_obs, n_new, acc)

def sx_loop(n: Nat, st: Sx, +k: U32, +n_obs: U32, +n_new: U32) -> Sx:
  match n, st:
    case 0n, r:
      r
    case 1n+p, Sx{ob, t, acc}:
      +aa = acc
      sx_loop(p, sx_at(Array.get(U32, ob, k), t, k, n_obs, n_new, aa), (k + 1 : U32), n_obs, n_new)

# the counts back, the totals kept, and whether the block ends
type Bq is Type:
  Bq{fl: Array<U32>, ob: Array<U32>, stop: Bool}

def bq_dec(fl: Array<U32>, ob: Array<U32>, t: Array<U32>, +nt: U32, end: Bool) -> Bq:
  match end:
    case True{}:
      Bq{fl, ob, True{}}
    case False{}:
      Bq{fl, Array.set(U32, t, 10, nt), False{}}

def bq_sx(sx: Sx, fl: Array<U32>, +n_obs: U32, +n_new: U32, +cov: U32, +nt: U32) -> Bq:
  match sx:
    case Sx{ob, t, acc}:
      +d = acc
      bq_dec(fl, ob, t, nt, U32.is_ge((d + (cov / 4096) * n_obs : U32), ((n_new * 200 / 512) * n_obs : U32)))

def bq_go(fl: Array<U32>, ob: Array<U32>, t: Array<U32>, +n_obs: U32, +n_new: U32, +cov: U32, +nt: U32, go: Bool) -> Bq:
  match go:
    case True{}:
      bq_sx(sx_loop(10n, Sx{ob, t, 0}, 0, n_obs, n_new), fl, n_obs, n_new, cov, nt)
    case False{}:
      Bq{fl, Array.set(U32, t, 10, nt), False{}}

def bq_kc(kc: Kc, ob: Array<U32>, +n_obs: U32, +n_new: U32, +cov: U32, +left: U32, +nt: U32) -> Bq:
  match kc:
    case Kc{fl, t}:
      bq_go(fl, ob, t, n_obs, n_new, cov, nt, U32.is_ge(cov, 10000) && U32.is_ge(left, 10000) && U32.is_gt(n_obs, 0))

def bq_sn(r: Array<U32> & U32, fl: Array<U32>, +nt: U32, +cov: U32, +left: U32) -> Bq:
  (ob, sn) = r
  +s = sn
  bq_kc(kc_loop(286n, Kc{fl, Array.new(U32, 4n, 0)}, 0), ob, s, (nt - s : U32), cov, left, nt)

# the split check, nt tokens into the block and ob[10] of them at the last
# check: the new ones' classes against the old ones'
def bq_due(fl: Array<U32>, ob: Array<U32>, +nt: U32, +cov: U32, +left: U32) -> Bq:
  bq_sn(Array.get(U32, ob, 10), fl, nt, cov, left)

# the token state of a block: the words, the count, the literal/length
# and distance counts, the bytes covered, the class totals at the last
# split check, and mk: the pass stops when the count is a multiple of
# mk + 1. The lazy levels split blocks (mk 511, at most 32768 tokens); the
# greedy ones, where the checks cost more time than they save bytes, end a
# block at 16384 tokens (mk 16383).
type Ts is Type:
  Ts{tk: Array<U32>, nt: U32, fl: Array<U32>, fd: Array<U32>, cov: U32, ob: Array<U32>, mk: U32}

def ts_mk(+slow: Bool) -> U32:
  pick(slow, 4294967295, 16383)

def ts_new(+mk: U32) -> Ts:
  Ts{Array.new(U32, U32.to_nat(pick(U32.is_eq(mk, 16383), 15, 16)), 0), 0, Array.new(U32, 9n, 0), Array.new(U32, 5n, 0), 0, Array.new(U32, 4n, 0), mk}

def ts_put(tk: Array<U32>, +nt: U32, +w0: U32, +w1: U32) -> Array<U32>:
  Array.set(U32, Array.set(U32, tk, (nt << 1n : U32), w0), ((nt << 1n) + 1 : U32), w1)

# the flag says the block ends: 32768 tokens, or the split heuristic
def ts_fin(bq: Bq, tk: Array<U32>, +nt: U32, fd: Array<U32>, +cov: U32, +mk: U32) -> Ts & Bool:
  match bq:
    case Bq{fl, ob, stop}:
      (Ts{tk, nt, fl, fd, cov, ob, mk}, stop)

def ts_cap(tk: Array<U32>, +nt: U32, fl: Array<U32>, fd: Array<U32>, +cov: U32, ob: Array<U32>, +mk: U32, +left: U32, cap: Bool) -> Ts & Bool:
  match cap:
    case True{}:
      (Ts{tk, nt, fl, fd, cov, ob, mk}, True{})
    case False{}:
      ts_fin(bq_due(fl, ob, nt, cov, left), tk, nt, fd, cov, mk)

def ts_go(tk: Array<U32>, +nt: U32, fl: Array<U32>, fd: Array<U32>, +cov: U32, ob: Array<U32>, +mk: U32, +left: U32, split: Bool) -> Ts & Bool:
  match split:
    case True{}:
      ts_cap(tk, nt, fl, fd, cov, ob, mk, left, U32.is_ge(nt, 32760))
    case False{}:
      (Ts{tk, nt, fl, fd, cov, ob, mk}, True{})

# at a 512th token, left bytes after it: whether the block ends
def ts_split(st: Ts, +left: U32) -> Ts & Bool:
  match st:
    case Ts{tk, nt, fl, fd, cov, ob, mk}:
      +m = mk
      ts_go(tk, nt, fl, fd, cov, ob, m, left, U32.is_eq(m, 4294967295))

# a literal; the flag says it is a 512th token, when the block may end
def ts_lit(st: Ts, +b: U32) -> Ts & Bool:
  match st:
    case Ts{tk, nt, fl, fd, cov, ob, mk}:
      +k = nt
      +m = mk
      (Ts{ts_put(tk, k, b, 0), (k + 1 : U32), bump(fl, b), fd, (cov + 1 : U32), ob, m}, U32.is_eq(((k + 1) .&. m : U32), 0))

def ts_len(st: Ts, +len: U32, +dist: U32) -> Ts & Bool:
  match st:
    case Ts{tk, nt, fl, fd, cov, ob, mk}:
      +k = nt
      +m = mk
      +l = (len - 3 : U32)
      +lg = U32.from_nat(U32.log2(l))
      +c = pick(U32.is_eq(len, 258), 28, pick(U32.is_lt(l, 8), l, (4 * lg - 4 + (U32.shrn(l, U32.to_nat((lg - 2 : U32))) .&. 3) : U32)))
      +x = (dist - 1 : U32)
      +xg = U32.from_nat(U32.log2(x))
      +d = pick(U32.is_lt(x, 4), x, (2 * xg + (U32.shrn(x, U32.to_nat((xg - 1 : U32))) .&. 1) : U32))
      (Ts{ts_put(tk, k, tk_w0((257 + c : U32), (len - len_base(c) : U32), extra_of(False{}, c), d, extra_of(True{}, d)), (dist - dist_base(d) : U32)), (k + 1 : U32), bump(fl, (257 + c : U32)), bump(fd, d), (cov + len : U32), ob, m}, U32.is_eq(((k + 1) .&. m : U32), 0))

def trev(l: List<&2, Tok>, acc: List<&2, Tok>) -> List<&2, Tok>:
  match l:
    case Nil{}:
      acc
    case Con{h, t}:
      trev(t, h <> acc)

# Matcher
# -------
# hd[hash of the 4 bytes at a position] holds the last position + 1 with
# that hash and prev[pos & 32767] the one before it, so a chain walks back
# through the window over candidates that rarely differ before their fifth
# byte; a one-entry table on 3-byte hashes offers a match of 3 besides. A level picks the knobs: chain caps the walk,
# nice ends it early on a long enough match, and on the lazy levels a
# match is held back one byte to see if the next position does better
# (lazy stops that search once the held match is long enough, good
# shortens the chain for it). Levels 1-3 are greedy, and lazy is then
# the longest match whose inner positions still enter the table.
# Levels 6-9 walk shorter chains than zlib's (56, 96, 256 and 1024 against
# 128, 256, 1024 and 4096): split blocks win back the ratio, so each level
# still writes no more than zlib's on the Silesia corpus.

type Cf is Data:
  Cf{good: U32, lazy: U32, nice: U32, chain: U32, slow: Bool}

def cf_of(+l: U32) -> Cf:
  Cf{pick(U32.is_le(l, 4), 4, pick(U32.is_le(l, 7), 8, 32)),
    pick(U32.is_le(l, 3), (l + 3 : U32), pick(U32.is_eq(l, 4), 4, pick(U32.is_le(l, 6), 16, pick(U32.is_eq(l, 7), 32, pick(U32.is_eq(l, 8), 128, 258))))),
    pick(U32.is_le(l, 3), U32.shln(4, U32.to_nat(l)), pick(U32.is_eq(l, 4), 8, pick(U32.is_eq(l, 5), 24, pick(U32.is_eq(l, 6), 30, pick(U32.is_eq(l, 7), 48, pick(U32.is_eq(l, 8), 65, 258)))))),
    pick(U32.is_eq(l, 1), 4, pick(U32.is_eq(l, 2), 8, pick(U32.is_eq(l, 3), 32, pick(U32.is_eq(l, 4), 4, pick(U32.is_eq(l, 5), 12, pick(U32.is_eq(l, 6), 16, pick(U32.is_eq(l, 7), 24, pick(U32.is_eq(l, 8), 35, 200)))))))),
    U32.is_ge(l, 4)}

def cf_slow(cf: Cf) -> Bool:
  match cf:
    case Cf{good, lazy, nice, chain, slow}:
      slow

# Match extension keeps one linear input handle. The old implementation forked
# that handle for every candidate and joined it afterwards. On repetitive data,
# all workers then contended on the input array's atomic ownership metadata.
# The agreeing bytes of a step are the xor's trailing zero bytes (4 when it is
# 0: U32.ctz answers 32). Serially reading the two four-byte windows costs two more word reads per step,
# but leaves the shared input read-only and ownership-local to each chunk.
type Mw is Type:
  Mw{w: Array<U32>, a: U32, b: U32, len: U32, more: Bool}

def mw_cmp(r: Array<U32> & U32, +a: U32, +b: U32, +wa: U32, +len: U32, +maxlen: U32) -> Mw:
  (w, wb2) = r
  +x = U32.xor(wa, wb2)
  +eq4 = U32.is_eq(x, 0)
  +len2 = (len + (U32.from_nat(U32.ctz(x)) >> 3n : U32) : U32)
  Mw{w, (a + 4 : U32), (b + 4 : U32), pick(U32.is_gt(len2, maxlen), maxlen, len2), eq4 && U32.is_lt(len2, maxlen)}

def mw_b(r: Array<U32> & U32, +a: U32, +b: U32, +len: U32, +maxlen: U32) -> Mw:
  (w, wa) = r
  mw_cmp(Words.le32_at(w, b), a, b, wa, len, maxlen)

def mw_loop(fuel: Nat, st: Mw, +maxlen: U32) -> Mw:
  match fuel, st:
    case 0n, r:
      r
    case 1n+p, Mw{w, a, b, len, more}:
      match more:
        case False{}:
          Mw{w, a, b, len, False{}}
        case True{}:
          +aa = a
          +bb = b
          +ll = len
          mw_loop(p, mw_b(Words.le32_at(w, aa), aa, bb, ll, maxlen), maxlen)

def mw_fin(st: Mw) -> Array<U32> & U32:
  match st:
    case Mw{w, a, b, len, more}:
      (w, len)

# the hash tables: hd holds the 4-byte chain heads (the first 65536) and
# the one-entry 3-byte table (the next 32768); prev links the 4-byte chain
type In is Type:
  In{w: Array<U32>, hd: Array<U32>, prev: Array<U32>}

# the tables after an insert, the 4-byte chain's previous head and the
# 3-byte table's previous entry (positions + 1, 0 for none)
type Ix is Type:
  Ix{ht: In, c4: U32, c3: U32}

def ix_put4(r: Array<U32> & U32, w: Array<U32>, prev: Array<U32>, +j: U32, +h: U32, +c3: U32) -> Ix:
  (hd, cand) = r
  +c = cand
  Ix{In{w, Array.set(U32, hd, h, (j + 1 : U32)), Array.set(U32, prev, (j .&. 32767 : U32), c)}, c, c3}

def ix_put3(r: Array<U32> & U32, w: Array<U32>, prev: Array<U32>, +j: U32, +h: U32, +g: U32) -> Ix:
  (hd, c3) = r
  +cc = c3
  ix_put4(Array.get(U32, Array.set(U32, hd, g, (j + 1 : U32)), h), w, prev, j, h, cc)

# multiplicative hashes of the four bytes at j and of their low three
def ix_win(r: Array<U32> & U32, hd: Array<U32>, prev: Array<U32>, +j: U32) -> Ix:
  (w, v) = r
  +vv = v
  +h = ((vv * 506832829 : U32) >> 16n : U32)
  +g = (65536 + (((vv << 8n : U32) * 506832829 : U32) >> 17n : U32) : U32)
  ix_put3(Array.get(U32, hd, g), w, prev, j, h, g)

def ix_go(w: Array<U32>, hd: Array<U32>, prev: Array<U32>, +j: U32, ok: Bool) -> Ix:
  match ok:
    case False{}:
      Ix{In{w, hd, prev}, 0, 0}
    case True{}:
      ix_win(Words.le32_at(w, j), hd, prev, j)

# position j into both tables; nothing when fewer than 4 bytes remain
def ins_at(w: Array<U32>, hd: Array<U32>, prev: Array<U32>, +j: U32, +n: U32) -> Ix:
  ix_go(w, hd, prev, j, U32.is_lt((j + 3 : U32), n))

def ins_drop(r: Ix) -> In:
  match r:
    case Ix{ht, c4, c3}:
      ht

# positions j.. into the tables
def ins_loop(fuel: Nat, st: In, +j: U32, +n: U32) -> In:
  match fuel, st:
    case 0n, r:
      r
    case 1n+p, In{w, hd, prev}:
      ins_loop(p, ins_drop(ins_at(w, hd, prev, j, n)), (j + 1 : U32), n)

# the chain walk: the best length and distance so far, the four bytes at
# i (first) and the four ending at the best length (tail; at i while the
# best is under 4), and the candidate to try; more says it is live, in the
# window, and worth trying. A candidate is extended only when its four
# bytes at both places agree, so a chain on 4-byte hashes rarely extends
# a candidate that cannot do better.
type Ch is Type:
  Ch{w: Array<U32>, prev: Array<U32>, first: U32, bl: U32, bd: U32, tail: U32, cand: U32, more: Bool}

def ch_next(rp: Array<U32> & U32, w: Array<U32>, +first: U32, +bl: U32, +bd: U32, +tail: U32, +i: U32, +nice: U32, +left: U32) -> Ch:
  (prev, nxt) = rp
  +nx = nxt
  Ch{w, prev, first, bl, bd, tail, nx, U32.is_ne(nx, 0) && U32.is_le((i - (nx - 1) : U32), 32768) && U32.is_lt(bl, nice) && U32.is_gt(left, 1)}

def ch_skip(w: Array<U32>, prev: Array<U32>, +first: U32, +bl: U32, +bd: U32, +tail: U32, +c: U32, +i: U32, +nice: U32, +left: U32) -> Ch:
  ch_next(Array.get(U32, prev, ((c - 1) .&. 32767 : U32)), w, first, bl, bd, tail, i, nice, left)

def ch_tail(r: Array<U32> & U32, prev: Array<U32>, +first: U32, +l: U32, +d: U32, +c: U32, +i: U32, +nice: U32, +left: U32) -> Ch:
  (w, t) = r
  +tt = t
  ch_skip(w, prev, first, l, d, tt, c, i, nice, left)

def ch_upd(w: Array<U32>, prev: Array<U32>, +first: U32, +l: U32, +bl: U32, +bd: U32, +tail: U32, +c: U32, +d: U32, +i: U32, +nice: U32, +left: U32, better: Bool) -> Ch:
  match better:
    case True{}:
      ch_tail(Words.le32_at(w, (i + l - 3 : U32)), prev, first, l, d, c, i, nice, left)
    case False{}:
      ch_skip(w, prev, first, bl, bd, tail, c, i, nice, left)

def ch_len(r: Array<U32> & U32, prev: Array<U32>, +first: U32, +bl: U32, +bd: U32, +tail: U32, +c: U32, +d: U32, +i: U32, +nice: U32, +left: U32) -> Ch:
  (w, len) = r
  +l = len
  ch_upd(w, prev, first, l, bl, bd, tail, c, d, i, nice, left, U32.is_gt(l, bl))

def ch_ext(w: Array<U32>, prev: Array<U32>, +first: U32, +bl: U32, +bd: U32, +tail: U32, +c: U32, +d: U32, +i: U32, +maxlen: U32, +nice: U32, +left: U32, ok: Bool) -> Ch:
  match ok:
    case False{}:
      ch_skip(w, prev, first, bl, bd, tail, c, i, nice, left)
    case True{}:
      ch_len(mw_fin(mw_loop(64n, Mw{w, (i + 4 : U32), (c + 3 : U32), 4, U32.is_gt(maxlen, 4)}, maxlen)), prev, first, bl, bd, tail, c, d, i, nice, left)

def ch_head(r: Array<U32> & U32, prev: Array<U32>, +first: U32, +bl: U32, +bd: U32, +tail: U32, +c: U32, +d: U32, +i: U32, +maxlen: U32, +nice: U32, +left: U32) -> Ch:
  (w, h) = r
  ch_ext(w, prev, first, bl, bd, tail, c, d, i, maxlen, nice, left, U32.is_eq(h, first))

def ch_tq(w: Array<U32>, prev: Array<U32>, +first: U32, +bl: U32, +bd: U32, +tail: U32, +c: U32, +d: U32, +i: U32, +maxlen: U32, +nice: U32, +left: U32, same: Bool) -> Ch:
  match same:
    case False{}:
      ch_skip(w, prev, first, bl, bd, tail, c, i, nice, left)
    case True{}:
      ch_head(Words.le32_at(w, (c - 1 : U32)), prev, first, bl, bd, tail, c, d, i, maxlen, nice, left)

def ch_tl(r: Array<U32> & U32, prev: Array<U32>, +first: U32, +bl: U32, +bd: U32, +tail: U32, +c: U32, +d: U32, +i: U32, +maxlen: U32, +nice: U32, +left: U32) -> Ch:
  (w, t) = r
  ch_tq(w, prev, first, bl, bd, tail, c, d, i, maxlen, nice, left, U32.is_eq(t, tail))

def ch_loop(fuel: Nat, st: Ch, +i: U32, +maxlen: U32, +nice: U32, +left: U32) -> Ch:
  match fuel, st:
    case 0n, r:
      r
    case 1n+p, Ch{w, prev, first, bl, bd, tail, cand, more}:
      match more:
        case False{}:
          Ch{w, prev, first, bl, bd, tail, cand, False{}}
        case True{}:
          +c = cand
          +l = bl
          +b = pick(U32.is_lt(l, 3), 3, l)
          ch_loop(p, ch_tl(Words.le32_at(w, (c - 1 + b - 3 : U32)), prev, first, l, bd, tail, c, (i - (c - 1) : U32), i, maxlen, nice, left), i, maxlen, nice, (left - 1 : U32))

# the 3-byte table's candidate makes a match of 3 when its three bytes agree
# the walk starts from the best (bl, bd) with tail the four bytes ending at
# the larger of bl and 3
def ch_run(r: Array<U32> & U32, prev: Array<U32>, +first: U32, +bl: U32, +bd: U32, +cand: U32, +i: U32, +maxlen: U32, +chain: U32, +nice: U32) -> Ch:
  (w, t) = r
  +tt = t
  ch_loop(U32.to_nat(chain), Ch{w, prev, first, bl, bd, tt, cand, U32.is_ne(cand, 0) && U32.is_le((i - (cand - 1) : U32), 32768) && U32.is_gt(chain, 0) && U32.is_lt(bl, nice)}, i, maxlen, nice, chain)

# the 3-byte table's candidate makes a match of 3 when b0 < 3 and its three
# bytes agree
def ch_begin(r: Array<U32> & U32, prev: Array<U32>, +first: U32, +c3: U32, +cand: U32, +i: U32, +n: U32, +chain: U32, +nice: U32, +b0: U32) -> Ch:
  (w, v) = r
  +vv = v
  +hit = U32.is_lt(b0, 3) && U32.is_ne(c3, 0) && U32.is_le((i - (c3 - 1) : U32), 32768) && U32.is_eq((U32.xor(vv, first) .&. 16777215 : U32), 0)
  +bl = pick(hit, 3, b0)
  +maxlen = pick(U32.is_lt((n - i : U32), 258), (n - i : U32), 258)
  ch_run(Words.le32_at(w, (i + pick(U32.is_lt(bl, 3), 3, bl) - 3 : U32)), prev, first, bl, pick(hit, (i - (c3 - 1) : U32), 0), cand, i, maxlen, chain, nice)

def ch_first(r: Array<U32> & U32, prev: Array<U32>, +c3: U32, +cand: U32, +i: U32, +n: U32, +chain: U32, +nice: U32, +b0: U32) -> Ch:
  (w, f) = r
  +ff = f
  ch_begin(Words.le32_at(w, pick(U32.is_eq(c3, 0), i, (c3 - 1 : U32))), prev, ff, c3, cand, i, n, chain, nice, b0)

def ch_gate(w: Array<U32>, prev: Array<U32>, +i: U32, +n: U32, +cand: U32, +c3: U32, +chain: U32, +nice: U32, +b0: U32, go: Bool) -> Ch:
  match go:
    case False{}:
      Ch{w, prev, 0, b0, 0, 0, 0, False{}}
    case True{}:
      ch_first(Words.le32_at(w, i), prev, c3, cand, i, n, chain, nice, b0)

# matches longer than b0: the 3-byte candidate c3 (while b0 < 3), then the
# walk from the 4-byte head cand; search says it is wanted at all
def chain(w: Array<U32>, prev: Array<U32>, +i: U32, +n: U32, +cand: U32, +c3: U32, +chain: U32, +nice: U32, +b0: U32, search: Bool) -> Ch:
  ch_gate(w, prev, i, n, cand, c3, chain, nice, b0, search && U32.is_lt((i + 3 : U32), n))

# a match of 3 farther than 4096 back costs more than its literals
def too_far(+l: U32, +d: U32) -> U32:
  pick(U32.is_eq(l, 3) && U32.is_gt(d, 4096), 0, l)

# the pass: input, tables, the block's tokens, the position, and on the
# lazy levels the minimum match length ml (0 at a block's start), where it
# is next recomputed (rc) and the block's start (bg); stop says the pass
# stops: at the input's end, and where the block may end
type Lz is Type:
  Lz{w: Array<U32>, hd: Array<U32>, prev: Array<U32>, ts: Ts, i: U32, n: U32, ml: U32, rc: U32, bg: U32, done: Bool, stop: Bool}

# the pass stops at the input's end and at every 512th token, where the
# block loop decides whether the block ends
def lz_of(r: Ts & Bool, w: Array<U32>, hd: Array<U32>, prev: Array<U32>, +i: U32, +n: U32, +done: Bool) -> Lz:
  (ts, due) = r
  Lz{w, hd, prev, ts, i, n, 0, 0, 0, done, done || due}

# a match token; the pass resumes at i
def lz_match(ht: In, ts: Ts, +i: U32, +n: U32, +len: U32, +dist: U32) -> Lz:
  match ht:
    case In{w, hd, prev}:
      lz_of(ts_len(ts, len, dist), w, hd, prev, i, n, U32.is_ge(i, n))

# a literal token; the pass resumes at i
def lz_lit(r: Array<U32> & U32, hd: Array<U32>, prev: Array<U32>, ts: Ts, +i: U32, +n: U32) -> Lz:
  (w, b) = r
  lz_of(ts_lit(ts, b), w, hd, prev, i, n, U32.is_ge(i, n))

# Greedy levels
# -------------

def fa_ins(ht: In, +i: U32, +n: U32, +cl: U32, ins: Bool) -> In:
  match ins:
    case True{}:
      ins_loop(U32.to_nat((cl - 1 : U32)), ht, (i + 1 : U32), n)
    case False{}:
      ht

def fa_decide(w: Array<U32>, hd: Array<U32>, prev: Array<U32>, ts: Ts, +i: U32, +n: U32, +cl: U32, +cd: U32, +maxins: U32, hit: Bool) -> Lz:
  match hit:
    case True{}:
      lz_match(fa_ins(In{w, hd, prev}, i, n, cl, U32.is_le(cl, maxins)), ts, (i + cl : U32), n, cl, cd)
    case False{}:
      lz_lit(Words.byte_at(w, i), hd, prev, ts, (i + 1 : U32), n)

def fa_found(ch: Ch, hd: Array<U32>, ts: Ts, +i: U32, +n: U32, +maxins: U32) -> Lz:
  match ch:
    case Ch{w, prev, _, bl, bd, x, cand, more}:
      +d = bd
      +cl = too_far(bl, d)
      fa_decide(w, hd, prev, ts, i, n, cl, d, maxins, U32.is_ge(cl, 3))

def fa_ht(ht: In, +cand: U32, +c3: U32, ts: Ts, +i: U32, +n: U32, +cf: Cf) -> Lz:
  match ht, cf:
    case In{w, hd, prev}, Cf{good, lazy, nice, ch, slow}:
      fa_found(chain(w, prev, i, n, cand, c3, ch, nice, 0, True{}), hd, ts, i, n, lazy)

def fa_ins_at(r: Ix, ts: Ts, +i: U32, +n: U32, +cf: Cf) -> Lz:
  match r:
    case Ix{ht, c4, c3}:
      fa_ht(ht, c4, c3, ts, i, n, cf)

def fa_step(st: Lz, +cf: Cf) -> Lz:
  match st:
    case Lz{w, hd, prev, ts, i, n, ml, rc, bg, done, stop}:
      +ii = i
      +nn = n
      fa_ins_at(ins_at(w, hd, prev, ii, nn), ts, ii, nn, cf)

# Lazy levels
# -----------
# libdeflate's parse: a search at i, and with a match a search at i + 1 at
# half the depth; the later match wins when it is longer by enough for its
# offset (below 32760 tokens, 1023 times at most), a match reaching nice is
# taken at once, and a match of 3 more than 8192 back is a literal. A step
# resolves one such chain, and the block may end between steps.
#
# libdeflate's minimum match length: few distinct literals make short
# matches cost more than the literals they replace. It is counted from the
# block's first 4096 bytes, then again from the block's literal counts at
# 10000 bytes into the block and at doubling distances after that.

def min_len_of(+used: U32, +depth: U32) -> U32:
  +m = pick(U32.is_ge(used, 80), 3, pick(U32.is_lt(used, 6), 9, pick(U32.is_lt(used, 8), 8, pick(U32.is_lt(used, 10), 7, pick(U32.is_lt(used, 16), 6, pick(U32.is_lt(used, 45), 5, 4))))))
  +cap = pick(U32.is_lt(depth, 5), 4, pick(U32.is_lt(depth, 10), 5, pick(U32.is_lt(depth, 16), 7, 9)))
  pick(U32.is_lt(m, cap), m, cap)

# the distinct byte values among bytes j..
type Us is Type:
  Us{w: Array<U32>, u: Array<U32>}

def us_put(r: Array<U32> & U32, u: Array<U32>) -> Us:
  (w, b) = r
  Us{w, Array.set(U32, u, b, 1)}

def us_loop(n: Nat, st: Us, +j: U32) -> Us:
  match n, st:
    case 0n, r:
      r
    case 1n+p, Us{w, u}:
      us_loop(p, us_put(Words.byte_at(w, j), u), (j + 1 : U32))

# a sum over entries k..: of the entries, or of those above cut
def sum_at(r: Array<U32> & U32, +cut: U32, +acc: U32, +all: Bool) -> Array<U32> & U32:
  (a, v) = r
  +vv = v
  (a, (acc + pick(all, vv, b2u(U32.is_gt(vv, cut))) : U32))

def sum_loop(n: Nat, st: Array<U32> & U32, +k: U32, +cut: U32, +all: Bool) -> Array<U32> & U32:
  match n, st:
    case 0n, r:
      r
    case 1n+p, (a, acc):
      +aa = acc
      sum_loop(p, sum_at(Array.get(U32, a, k), cut, aa, all), (k + 1 : U32), cut, all)

def ml_used(r: Array<U32> & U32, +depth: U32) -> U32:
  (u, c) = r
  +cc = c
  min_len_of(cc, depth)

def us_ml(st: Us, +depth: U32) -> Array<U32> & U32:
  match st:
    case Us{w, u}:
      (w, ml_used(sum_loop(256n, (u, 0), 0, 0, True{}), depth))

def ml_go(w: Array<U32>, +i: U32, +n: U32, +depth: U32, big: Bool) -> Array<U32> & U32:
  match big:
    case False{}:
      (w, 3)
    case True{}:
      us_ml(us_loop(U32.to_nat(pick(U32.is_lt((n - i : U32), 4096), (n - i : U32), 4096)), Us{w, Array.new(U32, 8n, 0)}, i), depth)

# at a block's start, from its first 4096 bytes (3 under 512 bytes)
def ml_scan(w: Array<U32>, +i: U32, +n: U32, +depth: U32) -> Array<U32> & U32:
  ml_go(w, i, n, depth, U32.is_ge((n - i : U32), 512))

def ts_ml_n(r: Array<U32> & U32, tk: Array<U32>, +nt: U32, fd: Array<U32>, +cov: U32, ob: Array<U32>, +mk: U32, +depth: U32) -> Ts & U32:
  (fl, c) = r
  +cc = c
  (Ts{tk, nt, fl, fd, cov, ob, mk}, min_len_of(cc, depth))

def ts_ml_t(r: Array<U32> & U32, tk: Array<U32>, +nt: U32, fd: Array<U32>, +cov: U32, ob: Array<U32>, +mk: U32, +depth: U32) -> Ts & U32:
  (fl, tot) = r
  +t = tot
  ts_ml_n(sum_loop(256n, (fl, 0), 0, (t >> 10n : U32), False{}), tk, nt, fd, cov, ob, mk, depth)

# later in the block, from its literal counts: those above 1/1024 of them
def ts_ml(st: Ts, +depth: U32) -> Ts & U32:
  match st:
    case Ts{tk, nt, fl, fd, cov, ob, mk}:
      ts_ml_t(sum_loop(256n, (fl, 0), 0, 0, True{}), tk, nt, fd, cov, ob, mk, depth)

def ts_nt(st: Ts) -> Ts & U32:
  match st:
    case Ts{tk, nt, fl, fd, cov, ob, mk}:
      +k = nt
      (Ts{tk, k, fl, fd, cov, ob, mk}, k)

def ts_due_sn(r: Array<U32> & U32, tk: Array<U32>, +nt: U32, fl: Array<U32>, fd: Array<U32>, +cov: U32, +mk: U32) -> Ts & Bool:
  (ob, sn) = r
  +s = sn
  (Ts{tk, nt, fl, fd, cov, ob, mk}, U32.is_ge(nt, 32760) || U32.is_ge((nt - s : U32), 512))

# after a step: whether the block may end (32760 tokens, or 512 since the
# last split check, whose token count ob[10] keeps)
def ts_due(st: Ts) -> Ts & Bool:
  match st:
    case Ts{tk, nt, fl, fd, cov, ob, mk}:
      ts_due_sn(Array.get(U32, ob, 10), tk, nt, fl, fd, cov, mk)

# the end of a step at i
def ld_fin(r: Ts & Bool, w: Array<U32>, hd: Array<U32>, prev: Array<U32>, +i: U32, +n: U32, +ml: U32, +rc: U32, +bg: U32) -> Lz:
  (ts, due) = r
  +dn = U32.is_ge(i, n)
  Lz{w, hd, prev, ts, i, n, ml, rc, bg, dn, dn || due}

def ld_end(r: Ts & Bool, w: Array<U32>, hd: Array<U32>, prev: Array<U32>, +i: U32, +n: U32, +ml: U32, +rc: U32, +bg: U32) -> Lz:
  (ts, d) = r
  ld_fin(ts_due(ts), w, hd, prev, i, n, ml, rc, bg)

def ld_lit(r: Array<U32> & U32, hd: Array<U32>, prev: Array<U32>, ts: Ts, +i: U32, +n: U32, +ml: U32, +rc: U32, +bg: U32) -> Lz:
  (w, b) = r
  ld_end(ts_lit(ts, b), w, hd, prev, i, n, ml, rc, bg)

def ld_match(ht: In, ts: Ts, +i: U32, +n: U32, +ml: U32, +rc: U32, +bg: U32, +len: U32, +dist: U32) -> Lz:
  match ht:
    case In{w, hd, prev}:
      ld_end(ts_len(ts, len, dist), w, hd, prev, i, n, ml, rc, bg)

# The lookahead chain: the tables, the tokens, the position after the
# current match's start, the current match, the tries left (improve while
# above 1) and fin once the match is decided and its inner positions
# entered.
type Lc is Type:
  Lc{ht: In, ts: Ts, i: U32, bl: U32, bd: U32, left: U32, fin: Bool}

def lc_imp(r: Ts & Bool, ht: In, +i: U32, +nl: U32, +nd: U32, +left: U32) -> Lc:
  (ts, d) = r
  Lc{ht, ts, i, nl, nd, (left - 1 : U32), False{}}

def lc_lit(r: Array<U32> & U32, hd: Array<U32>, prev: Array<U32>, ts: Ts, +i: U32, +nl: U32, +nd: U32, +left: U32) -> Lc:
  (w, b) = r
  lc_imp(ts_lit(ts, b), In{w, hd, prev}, i, nl, nd, left)

def lc_better(w: Array<U32>, hd: Array<U32>, prev: Array<U32>, ts: Ts, +i: U32, +n: U32, +bl: U32, +bd: U32, +nl: U32, +nd: U32, +left: U32, better: Bool) -> Lc:
  match better:
    case True{}:
      lc_lit(Words.byte_at(w, (i - 2 : U32)), hd, prev, ts, i, nl, nd, left)
    case False{}:
      Lc{ins_loop(U32.to_nat((bl - 2 : U32)), In{w, hd, prev}, i, n), ts, (i + bl - 2 : U32), bl, bd, left, True{}}

# the search at i found (nl, nd); i is past it
def lc_cmp(chn: Ch, hd: Array<U32>, r: Ts & U32, +i: U32, +n: U32, +bl: U32, +bd: U32, +left: U32) -> Lc:
  match chn, r:
    case Ch{w, prev, _, nl, nd, x, cand, more}, (ts, nt):
      +l = nl
      +d = nd
      +k = nt
      lc_better(w, hd, prev, ts, i, n, bl, bd, l, d, left, U32.is_gt(left, 1) && U32.is_lt(k, 32760) && U32.is_ge(l, bl) && U32.is_gt((4 * (l - bl) + U32.from_nat(U32.log2(bd)) : U32), (2 + U32.from_nat(U32.log2(d)) : U32)))

def lc_next(r: Ix, ts: Ts, +i: U32, +n: U32, +bl: U32, +bd: U32, +left: U32, +ch: U32, +nice: U32) -> Lc:
  match r:
    case Ix{In{w, hd, prev}, c4, c3}:
      lc_cmp(chain(w, prev, i, n, c4, c3, (ch >> 1n : U32), nice, (bl - 1 : U32), True{}), hd, ts_nt(ts), (i + 1 : U32), n, bl, bd, left)

def ins_in(ht: In, +j: U32, +n: U32) -> Ix:
  match ht:
    case In{w, hd, prev}:
      ins_at(w, hd, prev, j, n)

def lc_nice(ht: In, ts: Ts, +i: U32, +n: U32, +bl: U32, +bd: U32, +left: U32, +ch: U32, +nice: U32, take: Bool) -> Lc:
  match take:
    case True{}:
      Lc{ins_loop(U32.to_nat((bl - 1 : U32)), ht, i, n), ts, (i + bl - 1 : U32), bl, bd, left, True{}}
    case False{}:
      lc_next(ins_in(ht, i, n), ts, i, n, bl, bd, left, ch, nice)

def lc_step(st: Lc, +n: U32, +ch: U32, +nice: U32) -> Lc:
  match st:
    case Lc{ht, ts, i, bl, bd, left, fin}:
      +b = bl
      lc_nice(ht, ts, i, n, b, bd, left, ch, nice, U32.is_ge(b, nice))

def lc_loop(fuel: Nat, st: Lc, +n: U32, +ch: U32, +nice: U32) -> Lc:
  match fuel, st:
    case 0n, r:
      r
    case 1n+p, Lc{ht, ts, i, bl, bd, left, fin}:
      match fin:
        case True{}:
          Lc{ht, ts, i, bl, bd, left, True{}}
        case False{}:
          lc_loop(p, lc_step(Lc{ht, ts, i, bl, bd, left, False{}}, n, ch, nice), n, ch, nice)

def ld_emit(st: Lc, +n: U32, +ml: U32, +rc: U32, +bg: U32) -> Lz:
  match st:
    case Lc{ht, ts, i, bl, bd, left, fin}:
      ld_match(ht, ts, i, n, ml, rc, bg, bl, bd)

def ld_pick(w: Array<U32>, hd: Array<U32>, prev: Array<U32>, ts: Ts, +i: U32, +n: U32, +ml: U32, +rc: U32, +bg: U32, +ch: U32, +nice: U32, +bl: U32, +bd: U32, lit: Bool) -> Lz:
  match lit:
    case True{}:
      ld_lit(Words.byte_at(w, i), hd, prev, ts, (i + 1 : U32), n, ml, rc, bg)
    case False{}:
      ld_emit(lc_loop(1025n, Lc{In{w, hd, prev}, ts, (i + 1 : U32), bl, bd, 1024, False{}}, n, ch, nice), n, ml, rc, bg)

def ld_found(chn: Ch, hd: Array<U32>, ts: Ts, +i: U32, +n: U32, +ml: U32, +rc: U32, +bg: U32, +ch: U32, +nice: U32) -> Lz:
  match chn:
    case Ch{w, prev, _, bl, bd, x, cand, more}:
      +l = bl
      +d = bd
      ld_pick(w, hd, prev, ts, i, n, ml, rc, bg, ch, nice, l, d, U32.is_lt(l, ml) || (U32.is_eq(l, 3) && U32.is_gt(d, 8192)))

def ld_search(r: Ix, ts: Ts, +i: U32, +n: U32, +ml: U32, +rc: U32, +bg: U32, +ch: U32, +nice: U32) -> Lz:
  match r:
    case Ix{In{w, hd, prev}, c4, c3}:
      ld_found(chain(w, prev, i, n, c4, c3, ch, nice, (ml - 1 : U32), True{}), hd, ts, i, n, ml, rc, bg, ch, nice)

def ld_rc2(r: Ts & U32, w: Array<U32>, hd: Array<U32>, prev: Array<U32>, +i: U32, +n: U32, +rc: U32, +bg: U32, +ch: U32, +nice: U32) -> Lz:
  (ts, m) = r
  +mm = m
  ld_search(ins_at(w, hd, prev, i, n), ts, i, n, mm, rc, bg, ch, nice)

# the minimum match length again once i reaches rc; rc then moves on by the
# block's length so far (to the input's end at most)
def ld_rc(w: Array<U32>, hd: Array<U32>, prev: Array<U32>, ts: Ts, +i: U32, +n: U32, +ml: U32, +rc: U32, +bg: U32, +ch: U32, +nice: U32, due: Bool) -> Lz:
  match due:
    case False{}:
      ld_search(ins_at(w, hd, prev, i, n), ts, i, n, ml, rc, bg, ch, nice)
    case True{}:
      ld_rc2(ts_ml(ts, ch), w, hd, prev, i, n, (rc + pick(U32.is_lt((n - rc : U32), (i - bg : U32)), (n - rc : U32), (i - bg : U32)) : U32), bg, ch, nice)

def ld_init(r: Array<U32> & U32, hd: Array<U32>, prev: Array<U32>, ts: Ts, +i: U32, +n: U32, +ch: U32, +nice: U32) -> Lz:
  (w, m) = r
  +mm = m
  ld_rc(w, hd, prev, ts, i, n, mm, (i + pick(U32.is_lt((n - i : U32), 10000), (n - i : U32), 10000) : U32), i, ch, nice, False{})

def ld_fresh(w: Array<U32>, hd: Array<U32>, prev: Array<U32>, ts: Ts, +i: U32, +n: U32, +ml: U32, +rc: U32, +bg: U32, +ch: U32, +nice: U32, fresh: Bool) -> Lz:
  match fresh:
    case True{}:
      ld_init(ml_scan(w, i, n, ch), hd, prev, ts, i, n, ch, nice)
    case False{}:
      ld_rc(w, hd, prev, ts, i, n, ml, rc, bg, ch, nice, U32.is_ge(i, rc))

def ld_step(st: Lz, +cf: Cf) -> Lz:
  match st, cf:
    case Lz{w, hd, prev, ts, i, n, ml, rc, bg, done, stop}, Cf{good, lazy, nice, ch, slow}:
      +m = ml
      ld_fresh(w, hd, prev, ts, i, n, m, rc, bg, ch, nice, U32.is_eq(m, 0))

def lz_mode(st: Lz, +cf: Cf, slow: Bool) -> Lz:
  match slow:
    case True{}:
      ld_step(st, cf)
    case False{}:
      fa_step(st, cf)

def lz_step(st: Lz, +cf: Cf) -> Lz:
  lz_mode(st, cf, cf_slow(cf))

# until the block is full or the input done
def lz_loop(fuel: Nat, st: Lz, +cf: Cf) -> Lz:
  match fuel, st:
    case 0n, r:
      r
    case 1n+p, Lz{w, hd, prev, ts, i, n, ml, rc, bg, done, stop}:
      match stop:
        case True{}:
          Lz{w, hd, prev, ts, i, n, ml, rc, bg, done, True{}}
        case False{}:
          lz_loop(p, lz_step(Lz{w, hd, prev, ts, i, n, ml, rc, bg, done, False{}}, cf), cf)

# Huffman code lengths
# --------------------
# counts to code lengths of at most limit bits. The live leaves sorted by
# (count, symbol) and the merged nodes in the order they are made are two
# queues whose fronts are the two lightest nodes, a leaf first on a tie:
# the tree a scan for the two lightest nodes would build, in n log n. A
# node's depth is its parent's plus one (a parent has a larger index), and
# while a length passes the limit the counts are halved, rounding up, and
# the tree rebuilt.

# the live leaves as count << 9 | symbol, in symbol order
def lk_put(f0: Array<U32>, acc: List<&2, U32>, +f: U32, +i: U32, live: Bool) -> Array<U32> & List<&2, U32>:
  match live:
    case True{}:
      (f0, ((f << 9n) .|. i : U32) <> acc)
    case False{}:
      (f0, acc)

def lk_at(r: Array<U32> & U32, acc: List<&2, U32>, +i: U32) -> Array<U32> & List<&2, U32>:
  (f0, f) = r
  +ff = f
  lk_put(f0, acc, ff, i, U32.is_ne(ff, 0))

def lk_loop(n: Nat, st: Array<U32> & List<&2, U32>, +i: U32) -> Array<U32> & List<&2, U32>:
  match n, st:
    case 0n, r:
      r
    case 1n+p, (f0, acc):
      lk_loop(p, lk_at(Array.get(U32, f0, i), acc, i), (i - 1 : U32))

# the queues: counts by node (merged nodes from n), parents, the leaves
# left, the front merged node qi and the node count
type Hq is Type:
  Hq{fq: Array<U32>, par: Array<U32>, lv: List<&2, U32>, qi: U32, cnt: U32}

# a taken node and its count; 4294967295 when both queues are empty
type Pk is Type:
  Pk{q: Hq, node: U32, f: U32}

def pk_sel(fq: Array<U32>, par: Array<U32>, +h: U32, t: List<&2, U32>, +qi: U32, +cnt: U32, +f: U32, leaf: Bool) -> Pk:
  match leaf:
    case True{}:
      Pk{Hq{fq, par, t, qi, cnt}, (h .&. 511 : U32), (h >> 9n : U32)}
    case False{}:
      Pk{Hq{fq, par, h <> t, (qi + 1 : U32), cnt}, qi, f}

def pk_cmp(r: Array<U32> & U32, par: Array<U32>, +h: U32, t: List<&2, U32>, +qi: U32, +cnt: U32) -> Pk:
  (fq, v) = r
  +f = v
  pk_sel(fq, par, h, t, qi, cnt, f, U32.is_le((h >> 9n : U32), f))

def pk_both(fq: Array<U32>, par: Array<U32>, +h: U32, t: List<&2, U32>, +qi: U32, +cnt: U32, q: Bool) -> Pk:
  match q:
    case False{}:
      Pk{Hq{fq, par, t, qi, cnt}, (h .&. 511 : U32), (h >> 9n : U32)}
    case True{}:
      pk_cmp(Array.get(U32, fq, qi), par, h, t, qi, cnt)

def pk_int(r: Array<U32> & U32, par: Array<U32>, +qi: U32, +cnt: U32) -> Pk:
  (fq, v) = r
  +f = v
  Pk{Hq{fq, par, [], (qi + 1 : U32), cnt}, qi, f}

def pk_merged(fq: Array<U32>, par: Array<U32>, +qi: U32, +cnt: U32, q: Bool) -> Pk:
  match q:
    case False{}:
      Pk{Hq{fq, par, [], qi, cnt}, 4294967295, 0}
    case True{}:
      pk_int(Array.get(U32, fq, qi), par, qi, cnt)

def pop(st: Hq) -> Pk:
  match st:
    case Hq{fq, par, Nil{}, qi, cnt}:
      +q = qi
      +c = cnt
      pk_merged(fq, par, q, c, U32.is_lt(q, c))
    case Hq{fq, par, Con{h, t}, qi, cnt}:
      +hh = h
      +q = qi
      +c = cnt
      pk_both(fq, par, hh, t, q, c, U32.is_lt(q, c))

# merging the two taken nodes; more says there were two
type Mq is Type:
  Mq{q: Hq, more: Bool}

def mq_do(q: Hq, +a: U32, +fa: U32, +b: U32, +fb: U32, ok: Bool) -> Mq:
  match q, ok:
    case r, False{}:
      Mq{r, False{}}
    case Hq{fq, par, lv, qi, cnt}, True{}:
      +c = cnt
      Mq{Hq{Array.set(U32, fq, c, (fa + fb : U32)), Array.set(U32, Array.set(U32, par, a, c), b, c), lv, qi, (c + 1 : U32)}, True{}}

def mq_join(pb: Pk, +a: U32, +fa: U32) -> Mq:
  match pb:
    case Pk{q, b, fb}:
      +bb = b
      mq_do(q, a, fa, bb, fb, U32.is_ne(bb, 4294967295))

def mq_go(q: Hq, +a: U32, +fa: U32, ok: Bool) -> Mq:
  match ok:
    case False{}:
      Mq{q, False{}}
    case True{}:
      mq_join(pop(q), a, fa)

def mq_first(pa: Pk) -> Mq:
  match pa:
    case Pk{q, a, fa}:
      +aa = a
      mq_go(q, aa, fa, U32.is_ne(aa, 4294967295))

def mq_loop(n: Nat, st: Mq) -> Mq:
  match n, st:
    case 0n, r:
      r
    case 1n+p, Mq{q, more}:
      match more:
        case False{}:
          Mq{q, False{}}
        case True{}:
          mq_loop(p, mq_first(pop(q)))

# depths from the root down: dep[k] = dep[par[k]] + 1 for k below the root
# (a dead leaf's entry is unused)
type Dq is Type:
  Dq{par: Array<U32>, dep: Array<U32>}

def dq_put(r: Array<U32> & U32, par: Array<U32>, +k: U32) -> Dq:
  (dep, d) = r
  Dq{par, Array.set(U32, dep, k, (d + 1 : U32))}

def dq_par(r: Array<U32> & U32, dep: Array<U32>, +k: U32) -> Dq:
  (par, p) = r
  +pp = p
  dq_put(Array.get(U32, dep, pp), par, k)

def dq_loop(n: Nat, st: Dq, +k: U32) -> Dq:
  match n, st:
    case 0n, r:
      r
    case 1n+p, Dq{par, dep}:
      dq_loop(p, dq_par(Array.get(U32, par, k), dep, k), (k - 1 : U32))

# the lengths of the live leaves and the longest
type Ln is Type:
  Ln{f0: Array<U32>, dep: Array<U32>, lens: Array<U32>, mx: U32}

def ln_put(r: Array<U32> & U32, f0: Array<U32>, lens: Array<U32>, +i: U32, +mx: U32) -> Ln:
  (dep, d) = r
  +dd = d
  Ln{f0, dep, Array.set(U32, lens, i, dd), pick(U32.is_gt(dd, mx), dd, mx)}

def ln_go(f0: Array<U32>, dep: Array<U32>, lens: Array<U32>, +i: U32, +mx: U32, live: Bool) -> Ln:
  match live:
    case False{}:
      Ln{f0, dep, lens, mx}
    case True{}:
      ln_put(Array.get(U32, dep, i), f0, lens, i, mx)

def ln_at(rf: Array<U32> & U32, dep: Array<U32>, lens: Array<U32>, +i: U32, +mx: U32) -> Ln:
  (f0, f) = rf
  ln_go(f0, dep, lens, i, mx, U32.is_ne(f, 0))

def ln_loop(n: Nat, st: Ln, +i: U32) -> Ln:
  match n, st:
    case 0n, r:
      r
    case 1n+p, Ln{f0, dep, lens, mx}:
      ln_loop(p, ln_at(Array.get(U32, f0, i), dep, lens, i, mx), (i + 1 : U32))

# one build; over says a length passed the limit
type Hc is Type:
  Hc{f0: Array<U32>, lens: Array<U32>, mx: U32, over: Bool}

def hc_of(ln: Ln, +limit: U32) -> Hc:
  match ln:
    case Ln{f0, dep, lens, mx}:
      +m = mx
      Hc{f0, lens, m, U32.is_gt(m, limit)}

def hc_dq(dq: Dq, f0: Array<U32>, +n: U32, +limit: U32) -> Hc:
  match dq:
    case Dq{par, dep}:
      hc_of(ln_loop(U32.to_nat(n), Ln{f0, dep, Array.new(U32, 9n, 0), 0}, 0), limit)

def hc_mq(mq: Mq, f0: Array<U32>, +n: U32, +limit: U32) -> Hc:
  match mq:
    case Mq{Hq{fq, par, lv, qi, cnt}, more}:
      +root = (cnt - 1 : U32)
      hc_dq(dq_loop(U32.to_nat(root), Dq{par, Array.new(U32, 10n, 0)}, (root - 1 : U32)), f0, n, limit)

def gr_pair(st: Words.Gr) -> Array<U32> & Array<U32>:
  match st:
    case Words.Gr{src, dst}:
      (src, dst)

def hc_lk(r: Array<U32> & List<&2, U32>, fq: Array<U32>, +n: U32, +limit: U32) -> Hc:
  (f0, lv) = r
  hc_mq(mq_loop(U32.to_nat(n), Mq{Hq{fq, Array.new(U32, 10n, 0), List.sort(~U32, ~U32.is_le, lv), n, n}, True{}}), f0, n, limit)

def hc_mg(r: Array<U32> & Array<U32>, +n: U32, +limit: U32) -> Hc:
  (f0, fq) = r
  hc_lk(lk_loop(U32.to_nat(n), (f0, []), (n - 1 : U32)), fq, n, limit)

def hc_once(f0: Array<U32>, +n: U32, +limit: U32) -> Hc:
  hc_mg(gr_pair(Words.gr_loop(U32.to_nat(n), Words.Gr{f0, Array.new(U32, 10n, 0)}, 0)), n, limit)

def hv_put(r: Array<U32> & U32, +i: U32) -> Array<U32>:
  (a, v) = r
  +vv = v
  Array.set(U32, a, i, ((vv >> 1n) + (vv .&. 1) : U32))

# counts halved, rounding up so live stays live
def hv_loop(n: Nat, a: Array<U32>, +i: U32) -> Array<U32>:
  match n:
    case 0n:
      a
    case 1n+p:
      hv_loop(p, hv_put(Array.get(U32, a, i), i), (i + 1 : U32))

def hc_limit(n: Nat, st: Hc, +sz: U32, +limit: U32) -> Hc:
  match n, st:
    case 0n, r:
      r
    case 1n+p, Hc{f0, lens, mx, over}:
      match over:
        case False{}:
          Hc{f0, lens, mx, False{}}
        case True{}:
          hc_limit(p, hc_once(hv_loop(U32.to_nat(sz), f0, 0), sz, limit), sz, limit)

def hc_lens(st: Hc) -> Array<U32>:
  match st:
    case Hc{f0, lens, mx, over}:
      lens

# Validation
# ----------
# The built lengths are checked before use: a live symbol (nonzero count)
# has a length in 1..limit, any other 0, and the Kraft sum, 2^(15 - len)
# over live symbols, stays at most 2^15. A build that fails the check (none
# does in practice) falls back to every live symbol at length limit, a
# valid code since n <= 2^limit at every call. The round-trip proof
# (proof/hufflens.bend) needs only this check, not the Huffman build.

type Hk is Type:
  Hk{f0: Array<U32>, lens: Array<U32>, kr: U32, ok: Bool}

def hk_good(live: Bool, +l: U32, +limit: U32) -> Bool:
  match live:
    case True{}:
      U32.is_ne(l, 0) && U32.is_le(l, limit)
    case False{}:
      U32.is_eq(l, 0)

def hk_l(rl: Array<U32> & U32, f0: Array<U32>, +f: U32, +kr: U32, ok: Bool, +limit: U32) -> Hk:
  (lens, l) = rl
  +ll = l
  +live = U32.is_ne(f, 0)
  +kr2 = (kr + pick(live, U32.shln(1, U32.to_nat((15 - ll : U32))), 0) : U32)
  Hk{f0, lens, kr2, ok && hk_good(live, ll, limit) && U32.is_le(kr2, 32768)}

def hk_at(rf: Array<U32> & U32, lens: Array<U32>, +kr: U32, ok: Bool, +i: U32, +limit: U32) -> Hk:
  (f0, f) = rf
  +ff = f
  hk_l(Array.get(U32, lens, i), f0, ff, kr, ok, limit)

def hk_loop(n: Nat, st: Hk, +i: U32, +limit: U32) -> Hk:
  match n, st:
    case 0n, r:
      r
    case 1n+p, Hk{f0, lens, kr, ok}:
      hk_loop(p, hk_at(Array.get(U32, f0, i), lens, kr, ok, i, limit), (i + 1 : U32), limit)

type Ho is Type:
  Ho{f0: Array<U32>, lens: Array<U32>, out: Array<U32>}

# the length kept: the built one when the check passed, else limit if live
def ho_val(ok: Bool, +l: U32, +f: U32, +limit: U32) -> U32:
  match ok:
    case True{}:
      l
    case False{}:
      pick(U32.is_ne(f, 0), limit, 0)

def ho_put(rl: Array<U32> & U32, f0: Array<U32>, out: Array<U32>, +f: U32, +i: U32, +limit: U32, ok: Bool) -> Ho:
  (lens, l) = rl
  +ll = l
  Ho{f0, lens, Array.set(U32, out, i, ho_val(ok, ll, f, limit))}

def ho_at(rf: Array<U32> & U32, lens: Array<U32>, out: Array<U32>, +i: U32, +limit: U32, ok: Bool) -> Ho:
  (f0, f) = rf
  +ff = f
  ho_put(Array.get(U32, lens, i), f0, out, ff, i, limit, ok)

def ho_loop(n: Nat, st: Ho, +i: U32, +limit: U32, +ok: Bool) -> Ho:
  match n, st:
    case 0n, r:
      r
    case 1n+p, Ho{f0, lens, out}:
      ho_loop(p, ho_at(Array.get(U32, f0, i), lens, out, i, limit, ok), (i + 1 : U32), limit, ok)

def ho_out(st: Ho) -> Array<U32>:
  match st:
    case Ho{f0, lens, out}:
      out

def hl_fin(st: Hk, +n: U32, +limit: U32) -> Array<U32>:
  match st:
    case Hk{f0, lens, kr, ok}:
      +k = ok
      ho_out(ho_loop(U32.to_nat(n), Ho{f0, lens, Array.new(U32, 9n, 0)}, 0, limit, k))

def hl_run(r: Array<U32> & Array<U32>, +n: U32, +limit: U32) -> Array<U32>:
  (fa, fb) = r
  hl_fin(hk_loop(U32.to_nat(n), Hk{fb, hc_lens(hc_limit(30n, hc_once(fa, n, limit), n, limit)), 0, True{}}, 0, limit), n, limit)

def huff_lens(f0: Array<U32>, +n: U32, +limit: U32) -> Array<U32>:
  hl_run(Array.clone(U32, f0), n, limit)

# at least two live symbols, as a tree needs: 0 and 1 are bumped otherwise
type Nz is Type:
  Nz{a: Array<U32>, c: U32}

def nz_at(r: Array<U32> & U32, +c: U32) -> Nz:
  (a, v) = r
  Nz{a, (c + b2u(U32.is_ne(v, 0)) : U32)}

def nz_loop(n: Nat, st: Nz, +i: U32) -> Nz:
  match n, st:
    case 0n, r:
      r
    case 1n+p, Nz{a, c}:
      nz_loop(p, nz_at(Array.get(U32, a, i), c), (i + 1 : U32))

def nz_go(a: Array<U32>, few: Bool) -> Array<U32>:
  match few:
    case True{}:
      bump(bump(a, 0), 1)
    case False{}:
      a

def nz_fix(st: Nz) -> Array<U32>:
  match st:
    case Nz{a, c}:
      nz_go(a, U32.is_lt(c, 2))

def two_live(a: Array<U32>, +n: U32) -> Array<U32>:
  nz_fix(nz_loop(U32.to_nat(n), Nz{a, 0}, 0))

# Canonical codes
# ---------------
# next[l] is the first code of length l: (next[l-1] + count[l-1]) << 1

type Nx is Type:
  Nx{cnt: Array<U32>, next: Array<U32>}

def nx_at(rc: Array<U32> & U32, next: Array<U32>, +l: U32, +code: U32) -> Nx & U32:
  (cnt, c) = rc
  +cd = ((code + c) << 1n : U32)
  (Nx{cnt, Array.set(U32, next, (l + 1 : U32), cd)}, cd)

def nx_loop(n: Nat, st: Nx & U32, +l: U32) -> Nx:
  match n, st:
    case 0n, (r, code):
      r
    case 1n+p, (Nx{cnt, next}, code):
      nx_loop(p, nx_at(Array.get(U32, cnt, l), next, l, code), (l + 1 : U32))

# codes[i] = next[len[i]]++ for live symbols, stored bit-reversed: a
# Huffman code goes most significant bit first
type Cc is Type:
  Cc{lens: Array<U32>, next: Array<U32>, codes: Array<U32>}

def cc_skip(lens: Array<U32>, codes: Array<U32>, ro: Array<U32> & U32) -> Cc:
  (next, o) = ro
  Cc{lens, next, codes}

def cc_do(lens: Array<U32>, +l: U32, +i: U32, codes: Array<U32>, ro: Array<U32> & U32) -> Cc:
  (next, o) = ro
  +oo = o
  Cc{lens, Array.set(U32, next, l, (oo + 1 : U32)), Array.set(U32, codes, i, rev_bits(U32.to_nat(l), oo, 0))}

def cc_put(lens: Array<U32>, +l: U32, +i: U32, codes: Array<U32>, ro: Array<U32> & U32, live: Bool) -> Cc:
  match live:
    case False{}:
      cc_skip(lens, codes, ro)
    case True{}:
      cc_do(lens, l, i, codes, ro)

def cc_at(rl: Array<U32> & U32, next: Array<U32>, codes: Array<U32>, +i: U32) -> Cc:
  (lens, l) = rl
  +ll = l
  cc_put(lens, ll, i, codes, Array.get(U32, next, ll), U32.is_ne(ll, 0))

def cc_loop(n: Nat, st: Cc, +i: U32) -> Cc:
  match n, st:
    case 0n, r:
      r
    case 1n+p, Cc{lens, next, codes}:
      cc_loop(p, cc_at(Array.get(U32, lens, i), next, codes, i), (i + 1 : U32))

# a code table: lengths and codes by symbol
type Tb is Type:
  Tb{lens: Array<U32>, codes: Array<U32>}

def cc_tb(st: Cc) -> Tb:
  match st:
    case Cc{lens, next, codes}:
      Tb{lens, codes}

def tb_nx(st: Nx, lens: Array<U32>, +n: U32) -> Tb:
  match st:
    case Nx{cnt, next}:
      cc_tb(cc_loop(U32.to_nat(n), Cc{lens, next, Array.new(U32, 9n, 0)}, 0))

def tb_cs(st: Cs, +n: U32) -> Tb:
  match st:
    case Cs{lens, cnt}:
      tb_nx(nx_loop(15n, (Nx{Array.set(U32, cnt, 0, 0), Array.new(U32, 4n, 0)}, 0), 0), lens, n)

def tb_of(lens: Array<U32>, +n: U32) -> Tb:
  tb_cs(cnt_loop(U32.to_nat(n), Cs{lens, Array.new(U32, 4n, 0)}, 0), n)

# the writer with a table
type Ew is Type:
  Ew{bw: Bw, tb: Tb}

def tb_put(r: Array<U32> & U32, lens: Array<U32>, bw: Bw, +l: U32) -> Ew:
  (codes, c) = r
  Ew{bw_put(bw, c, l), Tb{lens, codes}}

def tb_at(r: Array<U32> & U32, codes: Array<U32>, bw: Bw, +sym: U32) -> Ew:
  (lens, l) = r
  +ll = l
  tb_put(Array.get(U32, codes, sym), lens, bw, ll)

def tb_code(bw: Bw, tb: Tb, +sym: U32) -> Ew:
  match tb:
    case Tb{lens, codes}:
      tb_at(Array.get(U32, lens, sym), codes, bw, sym)

# a code and the eb extra bits ex after it, in one write (at most 28 bits)
def tb_put_ex(r: Array<U32> & U32, lens: Array<U32>, bw: Bw, +l: U32, +ex: U32, +eb: U32) -> Ew:
  (codes, c) = r
  +cc = c
  Ew{bw_put(bw, (cc .|. U32.shln(ex, U32.to_nat(l)) : U32), (l + eb : U32)), Tb{lens, codes}}

def tb_at_ex(r: Array<U32> & U32, codes: Array<U32>, bw: Bw, +sym: U32, +ex: U32, +eb: U32) -> Ew:
  (lens, l) = r
  +ll = l
  tb_put_ex(Array.get(U32, codes, sym), lens, bw, ll, ex, eb)

def tb_code_ex(bw: Bw, tb: Tb, +sym: U32, +ex: U32, +eb: U32) -> Ew:
  match tb:
    case Tb{lens, codes}:
      tb_at_ex(Array.get(U32, lens, sym), codes, bw, sym, ex, eb)

# Header
# ------
# HLIT and HDIST count the codes up to the last live one; the lengths
# then go out run-length coded: 16 repeats the previous 3-6 times, 17
# gives 3-10 zeros, 18 11-138 zeros

# the count of codes up to the last live one, at least lo
type Lx is Type:
  Lx{a: Array<U32>, last: U32}

def lx_at(r: Array<U32> & U32, +i: U32, +last: U32) -> Lx:
  (a, v) = r
  Lx{a, pick(U32.is_ne(v, 0), (i + 1 : U32), last)}

def lx_loop(n: Nat, st: Lx, +i: U32) -> Lx:
  match n, st:
    case 0n, r:
      r
    case 1n+p, Lx{a, last}:
      lx_loop(p, lx_at(Array.get(U32, a, i), i, last), (i + 1 : U32))

# the same over cl_order, for HCLEN
def lo_loop(n: Nat, st: Lx, +i: U32) -> Lx:
  match n, st:
    case 0n, r:
      r
    case 1n+p, Lx{a, last}:
      lo_loop(p, lx_at(Array.get(U32, a, cl_order(i)), i, last), (i + 1 : U32))

def lx_of(st: Lx, +lo: U32) -> Array<U32> & U32:
  match st:
    case Lx{a, last}:
      +l = last
      (a, pick(U32.is_lt(l, lo), lo, l))

def used(a: Array<U32>, +n: U32, +lo: U32) -> Array<U32> & U32:
  lx_of(lx_loop(U32.to_nat(n), Lx{a, 0}, 0), lo)

def used_ord(a: Array<U32>, +lo: U32) -> Array<U32> & U32:
  lx_of(lo_loop(19n, Lx{a, 0}, 0), lo)

# dst[off + i] = src[i]
def ap_put(r: Array<U32> & U32, dst: Array<U32>, +i: U32, +off: U32) -> Sp:
  (src, v) = r
  Sp{src, Array.set(U32, dst, (off + i : U32), v)}

def ap_loop(n: Nat, st: Sp, +i: U32, +off: U32) -> Sp:
  match n, st:
    case 0n, r:
      r
    case 1n+p, Sp{src, dst}:
      ap_loop(p, ap_put(Array.get(U32, src, i), dst, i, off), (i + 1 : U32), off)

# the run-length tokens (reversed) and the code-length symbol counts
type Rt is Type:
  Rt{toks: List<&2, Tok>, fc: Array<U32>}

def rpush(st: Rt, +sym: U32, +ex: U32, +eb: U32) -> Rt:
  match st:
    case Rt{toks, fc}:
      Rt{Tok{sym, ex, eb, 0, 0, 0} <> toks, bump(fc, sym)}


# a run of r zeros: 11-138 go as an 18, 3-10 as a 17, one as a zero;
# the flags say which the run allows
def zrun(n: Nat, st: Rt, +r: U32, b11: Bool, b3: Bool, b1: Bool) -> Rt:
  match n, b11, b3, b1:
    case 0n, k1, k2, k3:
      st
    case 1n+p, True{}, k2, k3:
      +m = pick(U32.is_gt(r, 138), 138, r)
      +r2 = (r - m : U32)
      zrun(p, rpush(st, 18, (m - 11 : U32), 7), r2, U32.is_ge(r2, 11), U32.is_ge(r2, 3), U32.is_ge(r2, 1))
    case 1n+p, False{}, True{}, k3:
      zrun(p, rpush(st, 17, (r - 3 : U32), 3), 0, False{}, False{}, False{})
    case 1n+p, False{}, False{}, True{}:
      +r2 = (r - 1 : U32)
      zrun(p, rpush(st, 0, 0, 0), r2, U32.is_ge(r2, 11), U32.is_ge(r2, 3), U32.is_ge(r2, 1))
    case 1n+p, False{}, False{}, False{}:
      st

# r more copies of a length l already sent: 3-6 go as a 16, one sends
# l again
def lrun(n: Nat, st: Rt, +l: U32, +r: U32, b3: Bool, b1: Bool) -> Rt:
  match n, b3, b1:
    case 0n, k1, k2:
      st
    case 1n+p, True{}, k2:
      +m = pick(U32.is_gt(r, 6), 6, r)
      +r2 = (r - m : U32)
      lrun(p, rpush(st, 16, (m - 3 : U32), 2), l, r2, U32.is_ge(r2, 3), U32.is_ge(r2, 1))
    case 1n+p, False{}, True{}:
      +r2 = (r - 1 : U32)
      lrun(p, rpush(st, l, 0, 0), l, r2, U32.is_ge(r2, 3), U32.is_ge(r2, 1))
    case 1n+p, False{}, False{}:
      st

def run_go(st: Rt, +l: U32, +r: U32, zero: Bool) -> Rt:
  match zero:
    case True{}:
      zrun(U32.to_nat((r + 1 : U32)), st, r, U32.is_ge(r, 11), U32.is_ge(r, 3), U32.is_ge(r, 1))
    case False{}:
      lrun(U32.to_nat((r + 1 : U32)), rpush(st, l, 0, 0), l, (r - 1 : U32), U32.is_ge((r - 1 : U32), 3), U32.is_ge((r - 1 : U32), 1))

def run_emit(st: Rt, +l: U32, +r: U32) -> Rt:
  run_go(st, l, r, U32.is_eq(l, 0))

# the run of a length from i; more says the next entry may extend it
type Rn is Type:
  Rn{a: Array<U32>, r: U32, more: Bool}

def rn_at(rv: Array<U32> & U32, +r: U32, +i: U32, +l: U32, +total: U32) -> Rn:
  (a, v) = rv
  +eq = U32.is_eq(v, l)
  Rn{a, (r + b2u(eq) : U32), eq && U32.is_lt((i + r + 1 : U32), total)}

def rn_loop(n: Nat, st: Rn, +i: U32, +l: U32, +total: U32) -> Rn:
  match n, st:
    case 0n, r:
      r
    case 1n+p, Rn{a, r, more}:
      match more:
        case False{}:
          Rn{a, r, False{}}
        case True{}:
          +rr = r
          rn_loop(p, rn_at(Array.get(U32, a, (i + rr : U32)), rr, i, l, total), i, l, total)

# the lengths being coded: the array, the tokens and counts, the position
type Re is Type:
  Re{a: Array<U32>, toks: List<&2, Tok>, fc: Array<U32>, i: U32, more: Bool}

def re_of(a: Array<U32>, rt: Rt, +i: U32, +total: U32) -> Re:
  match rt:
    case Rt{toks, fc}:
      Re{a, toks, fc, i, U32.is_lt(i, total)}

def re_run(rn: Rn, toks: List<&2, Tok>, fc: Array<U32>, +i: U32, +l: U32, +total: U32) -> Re:
  match rn:
    case Rn{a, r, more}:
      +rr = r
      re_of(a, run_emit(Rt{toks, fc}, l, rr), (i + rr : U32), total)

def re_at(r: Array<U32> & U32, toks: List<&2, Tok>, fc: Array<U32>, +i: U32, +total: U32) -> Re:
  (a, l) = r
  +ll = l
  re_run(rn_loop(U32.to_nat(total), Rn{a, 1, U32.is_lt((i + 1 : U32), total)}, i, ll, total), toks, fc, i, ll, total)

def re_loop(n: Nat, st: Re, +total: U32) -> Re:
  match n, st:
    case 0n, r:
      r
    case 1n+p, Re{a, toks, fc, i, more}:
      match more:
        case False{}:
          Re{a, toks, fc, i, False{}}
        case True{}:
          +ii = i
          re_loop(p, re_at(Array.get(U32, a, ii), toks, fc, ii, total), total)

# Block
# -----

# the code-length lengths, 3 bits each in cl_order
type Hw is Type:
  Hw{bw: Bw, a: Array<U32>}

def hw_put(r: Array<U32> & U32, bw: Bw) -> Hw:
  (a, v) = r
  Hw{bw_put(bw, v, 3), a}

def hw_loop(n: Nat, st: Hw, +k: U32) -> Hw:
  match n, st:
    case 0n, r:
      r
    case 1n+p, Hw{bw, a}:
      hw_loop(p, hw_put(Array.get(U32, a, cl_order(k)), bw), (k + 1 : U32))

def ec_ex(st: Ew, +ex: U32, +eb: U32) -> Ew:
  match st:
    case Ew{bw, tb}:
      Ew{bw_put(bw, ex, eb), tb}

def ec_tok(t: Tok, st: Ew) -> Ew:
  match t, st:
    case Tok{sym, ex, eb, ds, dx, db}, Ew{bw, tb}:
      ec_ex(tb_code(bw, tb, sym), ex, eb)

def ec_loop(toks: List<&2, Tok>, st: Ew) -> Ew:
  match toks:
    case Nil{}:
      st
    case Con{h, t}:
      ec_loop(t, ec_tok(h, st))

# Block out
# ---------
# the writer persists across blocks. A block's tokens go out under the
# tables, then the end-of-block code

def bw_byte(st: Bw, +b: U32) -> Bw:
  match st:
    case Bw{ob, buf, cnt, more}:
      Bw{Words.put_byte(ob, b), buf, cnt, more}

# zeros to the next byte boundary
def bw_align(st: Bw) -> Bw:
  match st:
    case Bw{ob, buf, cnt, more}:
      +c = cnt
      bw_drain(bw_put(Bw{ob, buf, c, more}, 0, ((8 - c % 8) % 8 : U32)))

type Em is Type:
  Em{bw: Bw, lit: Tb, dst: Tb, tk: Array<U32>}

def em_dist(st: Ew, lit: Tb, tk: Array<U32>) -> Em:
  match st:
    case Ew{bw, dst}:
      Em{bw, lit, dst, tk}

def em_len(st: Ew, dst: Tb, +ds: U32, +dx: U32, +db: U32, tk: Array<U32>, islen: Bool) -> Em:
  match st, islen:
    case Ew{bw, lit}, False{}:
      Em{bw, lit, dst, tk}
    case Ew{bw, lit}, True{}:
      em_dist(tb_code_ex(bw, dst, ds, dx, db), lit, tk)

def em_tok(+w0: U32, +w1: U32, bw: Bw, lit: Tb, dst: Tb, tk: Array<U32>) -> Em:
  +sym = (w0 .&. 511 : U32)
  em_len(tb_code_ex(bw, lit, sym, ((w0 >> 9n) .&. 31 : U32), ((w0 >> 14n) .&. 7 : U32)), dst, ((w0 >> 17n) .&. 31 : U32), w1, ((w0 >> 22n) .&. 15 : U32), tk, U32.is_ge(sym, 257))

def em_w1(r: Array<U32> & U32, bw: Bw, lit: Tb, dst: Tb, +w0: U32) -> Em:
  (tk, w1) = r
  em_tok(w0, w1, bw, lit, dst, tk)

def em_w0(r: Array<U32> & U32, bw: Bw, lit: Tb, dst: Tb, +j: U32) -> Em:
  (tk, w0) = r
  em_w1(Array.get(U32, tk, ((j << 1n) + 1 : U32)), bw, lit, dst, w0)

def em_loop(k: Nat, st: Em, +j: U32) -> Em:
  match k, st:
    case 0n, r:
      r
    case 1n+p, Em{bw, lit, dst, tk}:
      em_loop(p, em_w0(Array.get(U32, tk, (j << 1n : U32)), bw, lit, dst, j), (j + 1 : U32))

def em_fin(st: Ew) -> Bw:
  match st:
    case Ew{bw, tb}:
      bw

def em_eob(st: Em) -> Bw:
  match st:
    case Em{bw, lit, dst, tk}:
      em_fin(tb_code(bw, lit, 256))

# the block's cost under the tables, in bits, end-of-block included
type Ct is Type:
  Ct{tk: Array<U32>, ll: Array<U32>, dl: Array<U32>, bits: U32}

def ct_dl(r: Array<U32> & U32, tk: Array<U32>, ll: Array<U32>, +bits: U32, +db: U32) -> Ct:
  (dl, l) = r
  Ct{tk, ll, dl, (bits + l + db : U32)}

def ct_len(tk: Array<U32>, ll: Array<U32>, dl: Array<U32>, +bits: U32, +ds: U32, +db: U32, islen: Bool) -> Ct:
  match islen:
    case False{}:
      Ct{tk, ll, dl, bits}
    case True{}:
      ct_dl(Array.get(U32, dl, ds), tk, ll, bits, db)

def ct_ll(r: Array<U32> & U32, tk: Array<U32>, dl: Array<U32>, +bits: U32, +w0: U32) -> Ct:
  (ll, l) = r
  ct_len(tk, ll, dl, (bits + l + ((w0 >> 14n) .&. 7) : U32), ((w0 >> 17n) .&. 31 : U32), ((w0 >> 22n) .&. 15 : U32), U32.is_ge((w0 .&. 511 : U32), 257))

def ct_w0(r: Array<U32> & U32, ll: Array<U32>, dl: Array<U32>, +bits: U32) -> Ct:
  (tk, w0) = r
  +v = w0
  ct_ll(Array.get(U32, ll, (v .&. 511 : U32)), tk, dl, bits, v)

def ct_loop(k: Nat, st: Ct, +j: U32) -> Ct:
  match k, st:
    case 0n, r:
      r
    case 1n+p, Ct{tk, ll, dl, bits}:
      ct_loop(p, ct_w0(Array.get(U32, tk, (j << 1n : U32)), ll, dl, bits), (j + 1 : U32))

def ct_swap(r: Array<U32> & U32, tk: Array<U32>, dl: Array<U32>, +bits: U32, +db: U32) -> Ct:
  (ll, l) = r
  Ct{tk, ll, dl, (bits + l + db : U32)}

def ct_eob(st: Ct) -> Ct:
  match st:
    case Ct{tk, ll, dl, bits}:
      ct_swap(Array.get(U32, ll, 256), tk, dl, bits, 0)

# the run-length tokens' cost under the code-length code
type Cr is Type:
  Cr{cl: Array<U32>, bits: U32}

def cr_at(r: Array<U32> & U32, +bits: U32, +eb: U32) -> Cr:
  (cl, l) = r
  Cr{cl, (bits + l + eb : U32)}

def cr_tok(t: Tok, cl: Array<U32>, +bits: U32) -> Cr:
  match t:
    case Tok{sym, ex, eb, ds, dx, db}:
      cr_at(Array.get(U32, cl, sym), bits, eb)

def cr_loop(l: List<&2, Tok>, st: Cr) -> Cr:
  match l, st:
    case Nil{}, r:
      r
    case Con{h, t}, Cr{cl, bits}:
      cr_loop(t, cr_tok(h, cl, bits))

def cr_of(st: Cr) -> Array<U32> & U32:
  match st:
    case Cr{cl, bits}:
      (cl, bits)

# Stored blocks
# -------------
# the bytes [start, start+cov) as stored blocks of up to 65535 bytes:
# BFINAL, BTYPE 00, zeros to the byte, LEN, its complement, the bytes.
# A final run ends with the final flag on its last block; a size that
# is a multiple of 65535 gets an empty last block

type Sb is Type:
  Sb{w: Array<U32>, bw: Bw}

def sb_put(r: Array<U32> & U32, bw: Bw) -> Sb:
  (w, b) = r
  Sb{w, bw_byte(bw, b)}

def sb_copy(n: Nat, st: Sb, +j: U32) -> Sb:
  match n, st:
    case 0n, r:
      r
    case 1n+p, Sb{w, bw}:
      sb_copy(p, sb_put(Words.byte_at(w, j), bw), (j + 1 : U32))

def sb_word(r: Array<U32> & U32, bw: Bw) -> Sb:
  (w, v) = r
  match bw:
    case Bw{ob, buf, cnt, more}:
      Sb{w, Bw{Words.put_word_at(ob, v), buf, cnt, more}}

def sb_words(n: Nat, st: Sb, +j: U32) -> Sb:
  match n, st:
    case 0n, r:
      r
    case 1n+p, Sb{w, bw}:
      sb_words(p, sb_word(Words.le32_at(w, j), bw), (j + 4 : U32))

def sb_fast(+len: U32, st: Sb, +j: U32) -> Sb:
  sb_copy(U32.to_nat((len .&. 3 : U32)), sb_words(U32.to_nat((len >> 2n : U32)), st, j), (j + (len .&. 4294967292 : U32) : U32))

def bw_reserve(st: Bw, +n: U32) -> Bw:
  match st:
    case Bw{ob, buf, cnt, more}:
      Bw{Words.reserve(ob, n), buf, cnt, more}

def sb_head(st: Sb, +len: U32, final: Bool) -> Sb:
  match st:
    case Sb{w, bw}:
      +l = len
      Sb{w, bw_reserve(bw_byte(bw_byte(bw_byte(bw_byte(bw_align(bw_put(bw_put(bw, b2u(final), 1), 0, 2)), (l .&. 255 : U32)), (l >> 8n : U32)), (U32.xor(l, 65535) .&. 255 : U32)), (U32.xor(l, 65535) >> 8n : U32)), l)}

def sb_loop(m: Nat, st: Sb, +k: U32, +start: U32, +cov: U32, +count: U32, +final: Bool) -> Sb:
  match m, st:
    case 0n, r:
      r
    case 1n+p, Sb{w, bw}:
      +at = (k * 65535 : U32)
      +len = pick(U32.is_gt((cov - at : U32), 65535), 65535, (cov - at : U32))
      sb_loop(p, sb_fast(len, sb_head(Sb{w, bw}, len, final && U32.is_eq((k + 1 : U32), count)), (start + at : U32)), (k + 1 : U32), start, cov, count, final)

def sb_pair(st: Sb) -> Array<U32> & Bw:
  match st:
    case Sb{w, bw}:
      (w, bw)

def stored_out(w: Array<U32>, bw: Bw, +start: U32, +cov: U32, final: Bool) -> Array<U32> & Bw:
  +count = (cov / 65535 + 1 : U32)
  sb_pair(sb_loop(U32.to_nat(count), Sb{w, bw}, 0, start, cov, count, final))

# Dynamic blocks
# --------------
# the tables from the counts, the run-length coded lengths, and the
# choice: stored when its bytes cost less than the coded block

def df_9(bw: Bw, w: Array<U32>) -> Array<U32> & Bw:
  (w, bw)

def df_8(tk: Array<U32>, +nt: U32, lit: Tb, dst: Tb, ew: Ew, w: Array<U32>) -> Array<U32> & Bw:
  match ew:
    case Ew{bw, clt}:
      df_9(em_eob(em_loop(U32.to_nat(nt), Em{bw, lit, dst, tk}, 0)), w)

def df_7(tk: Array<U32>, +nt: U32, ll: Array<U32>, dl: Array<U32>, ctoks: List<&2, Tok>, hw: Hw, w: Array<U32>) -> Array<U32> & Bw:
  match hw:
    case Hw{bw, cl}:
      df_8(tk, nt, tb_of(ll, 286), tb_of(dl, 30), ec_loop(trev(ctoks, []), Ew{bw, tb_of(cl, 19)}), w)

# BFINAL, BTYPE 10, then HLIT-257, HDIST-1, HCLEN-4 and the code-length lengths
def df_dyn(tk: Array<U32>, +nt: U32, ll: Array<U32>, dl: Array<U32>, ctoks: List<&2, Tok>, cl: Array<U32>, +hl: U32, +hd: U32, +hc: U32, bw: Bw, w: Array<U32>, final: Bool) -> Array<U32> & Bw:
  df_7(tk, nt, ll, dl, ctoks, hw_loop(U32.to_nat(hc), Hw{bw_put(bw_put(bw_put(bw_put(bw_put(bw, b2u(final), 1), 2, 2), (hl - 257 : U32), 5), (hd - 1 : U32), 5), (hc - 4 : U32), 4), cl}, 0), w)

def df_pick(tk: Array<U32>, +nt: U32, ll: Array<U32>, dl: Array<U32>, ctoks: List<&2, Tok>, cl: Array<U32>, +hl: U32, +hd: U32, +hc: U32, bw: Bw, w: Array<U32>, +start: U32, +cov: U32, final: Bool, stored: Bool) -> Array<U32> & Bw:
  match stored:
    case True{}:
      stored_out(w, bw, start, cov, final)
    case False{}:
      df_dyn(tk, nt, ll, dl, ctoks, cl, hl, hd, hc, bw, w, final)

def df_cost(ct: Ct, rc: Array<U32> & U32, ctoks: List<&2, Tok>, +nt: U32, +hl: U32, +hd: U32, +hc: U32, bw: Bw, w: Array<U32>, +start: U32, +cov: U32, final: Bool) -> Array<U32> & Bw:
  match ct:
    case Ct{tk, ll, dl, bits}:
      (cl, rbits) = rc
      +dyn = (17 + 3 * hc + rbits + bits : U32)
      df_pick(tk, nt, ll, dl, ctoks, cl, hl, hd, hc, bw, w, start, cov, final, U32.is_lt((8 * cov + 40 * (cov / 65535 + 1) + 8 : U32), dyn))

def df_6(tk: Array<U32>, +nt: U32, ll: Array<U32>, dl: Array<U32>, +ctoks: List<&2, Tok>, rc: Array<U32> & U32, +hl: U32, +hd: U32, bw: Bw, w: Array<U32>, +start: U32, +cov: U32, final: Bool) -> Array<U32> & Bw:
  (cl, hclen) = rc
  +hc = hclen
  df_cost(ct_eob(ct_loop(U32.to_nat(nt), Ct{tk, ll, dl, 0}, 0)), cr_of(cr_loop(ctoks, Cr{cl, 0})), ctoks, nt, hl, hd, hc, bw, w, start, cov, final)

def df_5(tk: Array<U32>, +nt: U32, ll: Array<U32>, dl: Array<U32>, re: Re, +hl: U32, +hd: U32, bw: Bw, w: Array<U32>, +start: U32, +cov: U32, final: Bool) -> Array<U32> & Bw:
  match re:
    case Re{all, ctoks, fc, i, more}:
      +ct = ctoks
      df_6(tk, nt, ll, dl, ct, used_ord(huff_lens(two_live(fc, 19), 19, 7), 4), hl, hd, bw, w, start, cov, final)

def df_4(tk: Array<U32>, +nt: U32, ll: Array<U32>, sp: Sp, +hl: U32, +hd: U32, bw: Bw, w: Array<U32>, +start: U32, +cov: U32, final: Bool) -> Array<U32> & Bw:
  match sp:
    case Sp{dl, all}:
      df_5(tk, nt, ll, dl, re_loop(U32.to_nat((hl + hd : U32)), Re{all, [], Array.new(U32, 5n, 0), 0, True{}}, (hl + hd : U32)), hl, hd, bw, w, start, cov, final)

def df_3(tk: Array<U32>, +nt: U32, sp: Sp, dl: Array<U32>, +hl: U32, +hd: U32, bw: Bw, w: Array<U32>, +start: U32, +cov: U32, final: Bool) -> Array<U32> & Bw:
  match sp:
    case Sp{ll, all}:
      df_4(tk, nt, ll, ap_loop(U32.to_nat(hd), Sp{dl, all}, 0, hl), hl, hd, bw, w, start, cov, final)

def df_2(tk: Array<U32>, +nt: U32, rl: Array<U32> & U32, rd: Array<U32> & U32, bw: Bw, w: Array<U32>, +start: U32, +cov: U32, final: Bool) -> Array<U32> & Bw:
  (ll, hlit) = rl
  (dl, hdist) = rd
  +hl = hlit
  +hd = hdist
  df_3(tk, nt, ap_loop(U32.to_nat(hl), Sp{ll, Array.new(U32, 9n, 0)}, 0, 0), dl, hl, hd, bw, w, start, cov, final)

def df_start(tk: Array<U32>, +nt: U32, fl: Array<U32>, fd: Array<U32>, bw: Bw, w: Array<U32>, +start: U32, +cov: U32, final: Bool, raw: Bool) -> Array<U32> & Bw:
  match raw:
    case True{}:
      stored_out(w, bw, start, cov, final)
    case False{}:
      df_2(tk, nt, used(huff_lens(two_live(bump(fl, 256), 286), 286, 15), 286, 257), used(huff_lens(two_live(fd, 30), 30, 15), 30, 1), bw, w, start, cov, final)

def df_1(ts: Ts, bw: Bw, w: Array<U32>, +iend: U32, final: Bool) -> Array<U32> & Bw:
  match ts:
    case Ts{tk, nt, fl, fd, cov, ob, mk}:
      +c = cov
      +k = nt
      df_start(tk, k, fl, fd, bw, w, (iend - c : U32), c, final, U32.is_gt((k * 100 : U32), (c * 99 : U32)))

# Blocks
# ------
# the pass runs a block's worth, the block goes out, the pass resumes;
# only a last chunk's last block carries the final flag

type Bk is Type:
  Bk{lz: Lz, bw: Bw, fin: Bool}

def bk_next(r: Array<U32> & Bw, hd: Array<U32>, prev: Array<U32>, +i: U32, +n: U32, +done: Bool, +mk: U32) -> Bk:
  (w, bw) = r
  Bk{Lz{w, hd, prev, ts_new(mk), i, n, 0, 0, 0, done, done}, bw, done}

def bk_emit(st: Lz, bw: Bw, +last: Bool, +mk: U32) -> Bk:
  match st:
    case Lz{w, hd, prev, ts, i, n, ml, rc, bg, done, stop}:
      +ii = i
      +dn = done
      bk_next(df_1(ts, bw, w, ii, dn && last), hd, prev, ii, n, dn, mk)

def bk_pick(lz: Lz, bw: Bw, +last: Bool, +mk: U32, end: Bool) -> Bk:
  match end:
    case True{}:
      bk_emit(lz, bw, last, mk)
    case False{}:
      Bk{lz, bw, False{}}

def bk_cont(r: Ts & Bool, w: Array<U32>, hd: Array<U32>, prev: Array<U32>, +i: U32, +n: U32, +ml: U32, +rc: U32, +bg: U32, +done: Bool, bw: Bw, +last: Bool, +mk: U32) -> Bk:
  (ts, end) = r
  +e = end
  bk_pick(Lz{w, hd, prev, ts, i, n, ml, rc, bg, done, False{}}, bw, last, mk, e)

def bk_dn(w: Array<U32>, hd: Array<U32>, prev: Array<U32>, ts: Ts, +i: U32, +n: U32, +ml: U32, +rc: U32, +bg: U32, +done: Bool, bw: Bw, +last: Bool, +mk: U32, fin: Bool) -> Bk:
  match fin:
    case True{}:
      bk_emit(Lz{w, hd, prev, ts, i, n, ml, rc, bg, done, True{}}, bw, last, mk)
    case False{}:
      bk_cont(ts_split(ts, (n - i : U32)), w, hd, prev, i, n, ml, rc, bg, done, bw, last, mk)

# a stretch of the pass: at the input's end the block goes out, at a 512th
# token the split check says whether it does
def bk_seg(st: Lz, bw: Bw, +last: Bool, +mk: U32) -> Bk:
  match st:
    case Lz{w, hd, prev, ts, i, n, ml, rc, bg, done, stop}:
      +dn = done
      bk_dn(w, hd, prev, ts, i, n, ml, rc, bg, dn, bw, last, mk, dn)

def bk_loop(fuel: Nat, st: Bk, +cf: Cf, +last: Bool, +lf: U32) -> Bk:
  match fuel, st:
    case 0n, r:
      r
    case 1n+p, Bk{lz, bw, fin}:
      match fin:
        case True{}:
          Bk{lz, bw, True{}}
        case False{}:
          bk_loop(p, bk_seg(lz_loop(U32.to_nat(lf), lz, cf), bw, last, ts_mk(cf_slow(cf))), cf, last, lf)

def lz_drop(lz: Lz, bw: Bw) -> Bw:
  match lz:
    case Lz{w, hd, prev, ts, i, n, pl, pd, pend, done, stop}:
      bw

def bk_bw(st: Bk) -> Bw:
  match st:
    case Bk{lz, bw, fin}:
      lz_drop(lz, bw)

# Chunks
# ------
# The input is split into 253952-byte chunks. The 8 KiB margin keeps an
# incompressible chunk plus DEFLATE framing inside its initial 256 KiB output
# Array. Every chunk gets a copy of its words, the 32768 bytes before its
# start included: those are the dictionary the tables see first. A chunk's
# stream ends byte aligned with an empty stored block unless it is the
# last, so the streams concatenate. The chunks form a balanced tree,
# and a parallel let forks over it.

type Ck is Type:
  Ck{a: Array<U32>, start: U32, n: U32, d: U32, last: Bool}

type Cq is Type:
  CLeaf{ck: Ck}
  CPair{l: Ck, r: Ck}
  CNode{l: Cq, r: Cq}

type Parts is Type:
  OLeaf{ob: Words.Sink}
  ONode{l: Parts, r: Parts}

# an empty stored block: BFINAL 0, BTYPE 00, zeros to the byte, 0, 65535
def stored_empty(bw: Bw) -> Bw:
  bw_byte(bw_byte(bw_byte(bw_byte(bw_align(bw_put(bw_put(bw, 0, 1), 0, 2)), 0), 0), 255), 255)

def ck_fin(bw: Bw, last: Bool) -> Words.Sink:
  match last:
    case True{}:
      bw_fin(bw)
    case False{}:
      bw_fin(stored_empty(bw))

def ck_end(st: Bk, last: Bool) -> Words.Sink:
  ck_fin(bk_bw(st), last)

# the chunk's stream: the dictionary goes into the tables, the pass
# starts past it
def ck_go(ht: In, +i0: U32, +n: U32, +cf: Cf, +last: Bool) -> Words.Sink:
  match ht:
    case In{w, hd, prev}:
      +dn = U32.is_ge(i0, n)
      ck_end(bk_loop(U32.to_nat(((n - i0) / 256 + 4 : U32)), Bk{Lz{w, hd, prev, ts_new(ts_mk(cf_slow(cf))), i0, n, 0, 0, 0, dn, dn}, Bw{Words.sink_new(), 0, 0, False{}}, False{}}, cf, last, (n - i0 + 4 : U32)), last)

def ck_run_at(a: Array<U32>, +start: U32, +n: U32, +d: U32, last: Bool, +cf: Cf) -> Words.Sink:
  +ss = start
  +dd = d
  +nn = n
  ck_go(ins_loop(U32.to_nat(dd), In{a, Array.new(U32, 17n, 0), Array.new(U32, 15n, 0)}, (ss - dd : U32), nn), ss, nn, cf, last)

def ck_run(ck: Ck, +cf: Cf) -> Words.Sink:
  match ck:
    case Ck{a, start, n, d, last}:
      ck_run_at(a, start, n, d, last, cf)

# Bottom pairs fork ck_run directly. That gives the compiler a fork-free task
# to leave for the saturated work phase instead of compressing a leaf while
# the recursive par_tree task is still growing the frontier.
def par_tree(t: Cq, +cf: Cf) -> Parts:
  match t:
    case CLeaf{ck}:
      OLeaf{ck_run(ck, cf)}
    case CPair{l, r}:
      a b = ck_run(l, cf) ck_run(r, cf)
      ONode{OLeaf{a}, OLeaf{b}}
    case CNode{l, r}:
      a b = par_tree(l, cf) par_tree(r, cf)
      ONode{a, b}

# the chunks as leaves, built from the last down so the list runs in order
# A chunk compresses a copy of its own words, from its dictionary's start
# to three spare words past its end, with positions counted from there. The
# largest chunk, 253952 bytes after a 32768-byte dictionary, fits 2^17 words.
type Cw is Type:
  Cw{src: Array<U32>, dst: Array<U32>}

def cp_put(r: Array<U32> & U32, dst: Array<U32>, +di: U32) -> Cw:
  (src, v) = r
  Cw{src, Array.set(U32, dst, di, v)}

def cp_loop(n: Nat, st: Cw, +si: U32, +di: U32) -> Cw:
  match n, st:
    case 0n, r:
      r
    case 1n+p, Cw{src, dst}:
      cp_loop(p, cp_put(Array.get(U32, src, si), dst, di), (si + 1 : U32), (di + 1 : U32))

def cp_pair(st: Cw) -> Array<U32> & Array<U32>:
  match st:
    case Cw{src, dst}:
      (src, dst)

# the words of bytes base.. e (base a multiple of 4) and three more
def chunk_copy(w: Array<U32>, +base: U32, +e: U32) -> Array<U32> & Array<U32>:
  cp_pair(cp_loop(U32.to_nat((((e - base + 3) >> 2n) + 3 : U32)), Cw{w, Array.new(U32, 17n, 0)}, (base >> 2n : U32), 0))

type Lv is Type:
  Lv{w: Array<U32>, acc: List<&1, Cq>}

def lv_add(r: Array<U32> & Array<U32>, acc: List<&1, Cq>, +start: U32, +n: U32, +d: U32, last: Bool) -> Lv:
  (w, chunk) = r
  Lv{w, CLeaf{Ck{chunk, start, n, d, last}} <> acc}

def lv_list(st: Lv) -> List<&1, Cq>:
  match st:
    case Lv{w, acc}:
      acc

# neighbours paired up, until one tree is left
def pair_node(a: Cq, b: Cq) -> Cq:
  match a, b:
    case CLeaf{x}, CLeaf{y}:
      CPair{x, y}
    case x, y:
      CNode{x, y}

def pair_up(l: List<&1, Cq>) -> List<&1, Cq>:
  match l:
    case Nil{}:
      []
    case Con{a, Nil{}}:
      [a]
    case Con{a, Con{b, t}}:
      pair_node(a, b) <> pair_up(t)

def pair_loop(fuel: Nat, l: List<&1, Cq>, +count: U32, single: Bool) -> List<&1, Cq>:
  match fuel, single:
    case 0n, k:
      l
    case 1n+p, True{}:
      l
    case 1n+p, False{}:
      pair_loop(p, pair_up(l), ((count + 1) / 2 : U32), U32.is_eq(((count + 1) / 2 : U32), 1))

def tree_only(t: List<&1, Cq>, h: Cq) -> Cq:
  match t:
    case Nil{}:
      h
    case Con{a, b}:
      h

def tree_head(l: List<&1, Cq>) -> Cq:
  match l:
    case Nil{}:
      CLeaf{Ck{Array.new(U32, 4n, 0), 0, 0, 0, True{}}}
    case Con{h, t}:
      tree_only(t, h)

# A bounded batch starts with dictionary bytes carried from the preceding
# batch, followed by four 248 KiB chunks per worker. At eight workers the input
# and worst-case output each stay near 8 MiB while the scheduler has enough
# jobs to balance files and compression ratios across workers.
def batch_lv_loop(m: Nat, st: Lv, +k: U32, +count: U32, +dict: U32, +n: U32, +final: Bool) -> Lv:
  match m, st:
    case 0n, r:
      r
    case 1n+p, Lv{w, acc}:
      +s = (dict + k * 253952 : U32)
      +left = (n - k * 253952 : U32)
      +e = (s + pick(U32.is_lt(left, 253952), left, 253952) : U32)
      +d = pick(U32.is_lt(s, 32768), s, 32768)
      +base = (((s - d) >> 2n) << 2n : U32)
      batch_lv_loop(p, lv_add(chunk_copy(w, base, e), acc, (s - base : U32), (e - base : U32), d, final && U32.is_eq((k + 1 : U32), count)), (k - 1 : U32), count, dict, n, final)

def batch_chunks(w: Array<U32>, +dict: U32, +n: U32, final: Bool) -> Cq:
  +count = pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))
  tree_head(pair_loop(32n, lv_list(batch_lv_loop(U32.to_nat(count), Lv{w, []}, (count - 1 : U32), count, dict, n, final)), count, U32.is_eq(count, 1)))

# A compressed leaf already ends on a byte boundary. Keep the leaves separate
# so IO can write them in order without copying them into another Bend Array.
def stored_bw(r: Array<U32> & Bw) -> Bw:
  (w, bw) = r
  bw

def deflate_batch_go(w: Array<U32>, +dict: U32, +n: U32, +level: U32, final: Bool, stored: Bool) -> Parts:
  match stored:
    case True{}:
      OLeaf{bw_fin(stored_bw(stored_out(w, Bw{Words.sink_new(), 0, 0, False{}}, dict, n, final)))}
    case False{}:
      par_tree(batch_chunks(w, dict, n, final), cf_of(level))

# the n bytes of w after its first dict bytes, which seed the matcher's
# window (32 KiB at most count), compressed at level 0-9 into a tree of
# Sinks that concatenate into one stream; final sets BFINAL on the last
# block, else the stream ends byte aligned so another can follow. w holds
# three spare zero words past dict + n.
def compress(w: Array<U32>, +dict: U32, +n: U32, +level: U32, final: Bool) -> Parts:
  deflate_batch_go(w, dict, n, level, final, U32.is_eq(level, 0))

def parts_list(parts: Parts, rest: List<&1, Words.Sink>) -> List<&1, Words.Sink>:
  match parts:
    case OLeaf{ob}:
      ob <> rest
    case ONode{l, r}:
      parts_list(l, parts_list(r, rest))
