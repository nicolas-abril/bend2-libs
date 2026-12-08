# DEFLATE, RFC 1951, as a relation: `Inflate<bytes, out, tail>` holds when
# the bytes begin with a DEFLATE stream that decodes to `out`, followed by
# `tail`. This file is the specification the codec is proved against: it
# is meant to be read beside the RFC, section by section, and has no
# decoder in it. Each type below is one structure of the format, and each
# of its constructors one case the RFC allows; a constructor's fields are
# the pieces of the bit string, with equations saying how they fit.
#
# Where the RFC leaves something open, this file decides, and says so:
# - a Huffman code must not be over-subscribed (Kraft sum at most 1), so
#   the canonical construction of 3.2.2 gives a prefix code; an incomplete
#   code is allowed (the RFC does not forbid one; zlib rejects most);
# - repeat code 16 needs a previous length (none at the start);
# - code 284 stands for lengths 227-257 only, as the table of 3.2.5 says
#   (extra bits 31, which would give 258, are not a length);
# - the bits after the final block, up to the next byte boundary, may be
#   anything; the stream ends with that byte.
import Base

# 3.1.1: bits and numbers
# -----------------------

# the n low bits of b (8 for a byte), least significant first
def byte_bits(n: Nat, +b: U32) -> List<&2, Bool>:
  match n:
    case 0n:
      Nil{}
    case 1n+k:
      U32.is_eq((b .&. 1 : U32), 1) <> byte_bits(k, (b >> 1n : U32))

# a byte string as the bits DEFLATE reads: each byte's bits, least
# significant first, the bytes in order
def bits_of(bs: List<&2, U32>) -> List<&2, Bool>:
  match bs:
    case Nil{}:
      Nil{}
    case b <> t:
      List.append(&2, Bool, byte_bits(8n, b), bits_of(t))

# every element is a byte
def is_bytes(bs: List<&2, U32>) -> Bool:
  match bs:
    case Nil{}:
      True{}
    case b <> t:
      Bool.and(U32.is_lt(b, 256), is_bytes(t))

# a number stored in bits, least significant bit first (header fields,
# extra bits, LEN and NLEN)
def lsb(bs: List<&2, Bool>) -> U32:
  match bs:
    case Nil{}:
      0
    case h <> t:
      (Bool.to_u32(h) + 2 * lsb(t) : U32)

# the n bits of code c, most significant first (Huffman codes are packed
# starting with their most significant bit)
def msb(+c: U32, +n: Nat) -> List<&2, Bool>:
  match n:
    case 0n:
      Nil{}
    case 1n+k:
      U32.is_eq((U32.shrn(c, k) .&. 1 : U32), 1) <> msb(c, k)

# 3.2.2: canonical Huffman codes
# ------------------------------
# A code is given by its code lengths, lens[s] for symbol s (0: unused).

# step 1: bl_count[l], the number of symbols with code length l
def bl_count(lens: List<&2, U32>, +l: U32) -> U32:
  match lens:
    case Nil{}:
      0
    case h <> t:
      (Bool.to_u32(U32.is_eq(h, l)) + bl_count(t, l) : U32)

# step 1 sets bl_count[0] = 0
def bl_count0(+lens: List<&2, U32>, l: Nat) -> U32:
  match l:
    case 0n:
      0
    case 1n+k:
      bl_count(lens, U32.from_nat(1n+k))

# step 2: next_code[bits], where code = (code + bl_count[bits-1]) << 1 for
# bits = 1, 2, ..., starting from code = 0
def next_code(+lens: List<&2, U32>, +bits: Nat) -> U32:
  match bits:
    case 0n:
      0
    case 1n+b:
      ((next_code(lens, b) + bl_count0(lens, b)) << 1n : U32)

# step 3: symbol s of length l > 0 gets next_code[l], counting up over the
# symbols of length l before it
def code_of(+lens: List<&2, U32>, +s: Nat, +l: U32) -> U32:
  (next_code(lens, U32.to_nat(l)) + bl_count(List.take(&2, U32, lens, s), l) : U32)

def codeword.len(+lens: List<&2, U32>, +s: Nat, +l: U32, z: Bool) -> Maybe<&2, List<&2, Bool>>:
  match z:
    case True{}:
      None{}
    case False{}:
      Some{msb(code_of(lens, s, l), U32.to_nat(l))}

def codeword.get(+lens: List<&2, U32>, +s: Nat, m: Maybe<&2, U32>) -> Maybe<&2, List<&2, Bool>>:
  match m:
    case None{}:
      None{}
    case Some{+l}:
      codeword.len(lens, s, l, U32.is_zero(l))

# the codeword of symbol s, its bits in the order they are read; None when
# s has no code (length 0, or past the end of lens)
def codeword(+lens: List<&2, U32>, s: U32) -> Maybe<&2, List<&2, Bool>>:
  +n = U32.to_nat(s)
  codeword.get(lens, n, List.get(&2, U32, lens, n))

# 2^(15 - l) for a length l in 1..15, 0 for an unused symbol
def kraft_one.if(+l: U32, z: Bool) -> U32:
  match z:
    case True{}:
      0
    case False{}:
      U32.shrn(32768, U32.to_nat(l))

def kraft_one(+l: U32) -> U32:
  kraft_one.if(l, U32.is_zero(l))

def kraft(lens: List<&2, U32>) -> U32:
  match lens:
    case Nil{}:
      0
    case h <> t:
      (kraft_one(h) + kraft(t) : U32)

def lens_le15(lens: List<&2, U32>) -> Bool:
  match lens:
    case Nil{}:
      True{}
    case h <> t:
      Bool.and(U32.is_le(h, 15), lens_le15(t))

# a usable code: lengths at most 15, not over-subscribed (the sum of
# 2^-len over the used symbols is at most 1)
def code_ok(+lens: List<&2, U32>) -> Bool:
  Bool.and(lens_le15(lens), U32.is_le(kraft(lens), 32768))

# 3.2.5: lengths and distances
# ----------------------------

# lengths for codes 257..285: base and extra bits
def LEN_BASE() -> List<&2, U32>:
  [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258]

def LEN_EXTRA() -> List<&2, U32>:
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0]

# distances for codes 0..29: base and extra bits
def DIST_BASE() -> List<&2, U32>:
  [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577]

def DIST_EXTRA() -> List<&2, U32>:
  [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13]

def at(xs: List<&2, U32>, i: Nat) -> U32:
  Maybe.default(&2, U32, List.get(&2, U32, xs, i), 0)

def len_extra(+c: U32) -> Nat:
  U32.to_nat(at(LEN_EXTRA(), U32.to_nat((c - 257 : U32))))

def dist_extra(+c: U32) -> Nat:
  U32.to_nat(at(DIST_EXTRA(), U32.to_nat(c)))

# the length of code c with extra bits e
def length(+c: U32, e: U32) -> U32:
  (at(LEN_BASE(), U32.to_nat((c - 257 : U32))) + e : U32)

# the distance of code c with extra bits e
def distance(+c: U32, e: U32) -> U32:
  (at(DIST_BASE(), U32.to_nat(c)) + e : U32)

# a length code: 257..285, and 284 only for 227..257
def len_code_ok(+c: U32, +e: U32) -> Bool:
  Bool.and(Bool.and(U32.is_le(257, c), U32.is_le(c, 285)), Bool.not(Bool.and(U32.is_eq(c, 284), U32.is_eq(e, 31))))

# 3.2.3: a <length, distance> pair copies the bytes one at a time, from
# distance d back in the output so far, so a copy may overlap itself
def copy(l: Nat, out: List<&2, U32>, +d: Nat) -> List<&2, U32>:
  match l:
    case 0n:
      out
    case 1n+k:
      +o = out
      copy(k, List.append(&2, U32, o, [at(o, Nat.sub(List.length(&2, U32, o), d))]), d)

# 3.2.6: the fixed codes
# ----------------------

def FIXED_LL() -> List<&2, U32>:
  List.append(&2, U32, List.replicate(U32, 144n, 8), List.append(&2, U32, List.replicate(U32, 112n, 9), List.append(&2, U32, List.replicate(U32, 24n, 7), List.replicate(U32, 8n, 8))))

def FIXED_DL() -> List<&2, U32>:
  List.replicate(U32, 32n, 5)

# 3.2.7: the code length code
# ---------------------------

# the order in which the code length code's lengths are stored
def CL_ORDER() -> List<&2, U32>:
  [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15]

def cl_place(order: List<&2, U32>, cs: List<&2, U32>, acc: List<&2, U32>) -> List<&2, U32>:
  match order cs:
    case o <> os c <> ct:
      cl_place(os, ct, List.set(&2, U32, acc, U32.to_nat(o), c))
    case _ _:
      acc

# the code length code's lengths by symbol, from the HCLEN + 4 stored in
# CL_ORDER's order (the rest are 0)
def cl_lengths(cs: List<&2, U32>) -> List<&2, U32>:
  cl_place(CL_ORDER(), cs, List.replicate(U32, 19n, 0))

# The relations
# -------------

# `Bits<n, bits, v, rest>`: bits begins with n bits holding the number v,
# least significant bit first, then rest
type Bits<-n: Nat, -bits: List<&2, Bool>, -v: U32, -rest: List<&2, Bool>> is Data:
  Bits{ex: List<&2, Bool>, hn: {List.length(&2, Bool, ex) == n : Nat}, hb: {bits == List.append(&2, Bool, ex, rest) : List<&2, Bool>}, hv: {lsb(ex) == v : U32}}

# `Sym<lens, bits, s, rest>`: bits begins with symbol s's codeword under
# the code with lengths lens, then rest
type Sym<-lens: List<&2, U32>, -bits: List<&2, Bool>, -s: U32, -rest: List<&2, Bool>> is Data:
  Sym{cw: List<&2, Bool>, hc: {codeword(lens, s) == Some{cw} : Maybe<&2, List<&2, Bool>>}, hb: {bits == List.append(&2, Bool, cw, rest) : List<&2, Bool>}}

# `Fields<w, k, bits, vs, rest>`: bits begins with k numbers of w bits
# each, vs, then rest
type Fields<-w: Nat, -k: Nat, -bits: List<&2, Bool>, -vs: List<&2, U32>, -rest: List<&2, Bool>> is Data:
  FNil{hk: {k == 0n : Nat}, hv: {vs == [] : List<&2, U32>}, hb: {bits == rest : List<&2, Bool>}}
  FCon{v: U32, b1: List<&2, Bool>, f: Bits<w, bits, v, b1>, k1: Nat, hk: {k == 1n+k1 : Nat}, vs1: List<&2, U32>, hv: {vs == v <> vs1 : List<&2, U32>}, r: Fields<w, k1, b1, vs1, rest>}

# 3.2.7: `Lens<cl, prev, bits, ls, rest>`: bits begins with code length
# symbols (under the code length code cl) that give the lengths ls, then
# rest; prev is the length before them (None at the start)
type Lens<-cl: List<&2, U32>, -prev: Maybe<&2, U32>, -bits: List<&2, Bool>, -ls: List<&2, U32>, -rest: List<&2, Bool>> is Data:
  LNil{hl: {ls == [] : List<&2, U32>}, hb: {bits == rest : List<&2, Bool>}}
  # 0 - 15: a code length
  LOne{c: U32, b1: List<&2, Bool>, s: Sym<cl, bits, c, b1>, hc: {U32.is_lt(c, 16) == True{} : Bool}, ls1: List<&2, U32>, hl: {ls == c <> ls1 : List<&2, U32>}, r: Lens<cl, Some{c}, b1, ls1, rest>}
  # 16: copy the previous length 3 - 6 times (2 extra bits)
  LCopy{p: U32, hp: {prev == Some{p} : Maybe<&2, U32>}, b1: List<&2, Bool>, s: Sym<cl, bits, 16, b1>, e: U32, b2: List<&2, Bool>, eb: Bits<2n, b1, e, b2>, ls1: List<&2, U32>, hl: {ls == List.append(&2, U32, List.replicate(U32, U32.to_nat((3 + e : U32)), p), ls1) : List<&2, U32>}, r: Lens<cl, Some{p}, b2, ls1, rest>}
  # 17: a length of 0, 3 - 10 times (3 extra bits)
  LZero{b1: List<&2, Bool>, s: Sym<cl, bits, 17, b1>, e: U32, b2: List<&2, Bool>, eb: Bits<3n, b1, e, b2>, ls1: List<&2, U32>, hl: {ls == List.append(&2, U32, List.replicate(U32, U32.to_nat((3 + e : U32)), 0), ls1) : List<&2, U32>}, r: Lens<cl, Some{0}, b2, ls1, rest>}
  # 18: a length of 0, 11 - 138 times (7 extra bits)
  LZeros{b1: List<&2, Bool>, s: Sym<cl, bits, 18, b1>, e: U32, b2: List<&2, Bool>, eb: Bits<7n, b1, e, b2>, ls1: List<&2, U32>, hl: {ls == List.append(&2, U32, List.replicate(U32, U32.to_nat((11 + e : U32)), 0), ls1) : List<&2, U32>}, r: Lens<cl, Some{0}, b2, ls1, rest>}

# 3.2.5: `Codes<ll, dl, out, bits, out2, rest>`: bits begins with a
# Huffman block's compressed data under the literal/length code ll and
# the distance code dl, up to and including the end-of-block code 256;
# out is the output before it (all earlier blocks included: a distance
# may reach into them), out2 the output after it
type Codes<-ll: List<&2, U32>, -dl: List<&2, U32>, -out: List<&2, U32>, -bits: List<&2, Bool>, -out2: List<&2, U32>, -rest: List<&2, Bool>> is Data:
  # 256: the end of the block
  Stop{s: Sym<ll, bits, 256, rest>, ho: {out == out2 : List<&2, U32>}}
  # 0 - 255: a literal byte
  Lit{x: U32, b1: List<&2, Bool>, s: Sym<ll, bits, x, b1>, hx: {U32.is_lt(x, 256) == True{} : Bool}, k: Codes<ll, dl, List.append(&2, U32, out, [x]), b1, out2, rest>}
  # 257 - 285: a length (and its extra bits), then a distance code 0 - 29
  # (and its extra bits), reaching no further back than the output so far
  Ref{c: U32, b1: List<&2, Bool>, s: Sym<ll, bits, c, b1>, e: U32, b2: List<&2, Bool>, eb: Bits<len_extra(c), b1, e, b2>, hc: {len_code_ok(c, e) == True{} : Bool}, dc: U32, b3: List<&2, Bool>, ds: Sym<dl, b2, dc, b3>, hd: {U32.is_lt(dc, 30) == True{} : Bool}, f: U32, b4: List<&2, Bool>, fb: Bits<dist_extra(dc), b3, f, b4>, hr: {Nat.is_le(U32.to_nat(distance(dc, f)), List.length(&2, U32, out)) == True{} : Bool}, k: Codes<ll, dl, copy(U32.to_nat(length(c, e)), out, U32.to_nat(distance(dc, f))), b4, out2, rest>}

# 3.2.3: `Block<out, bits, out2, rest>`: bits begins with one block's type
# and contents (its BFINAL bit already read), then rest
type Block<-out: List<&2, U32>, -bits: List<&2, Bool>, -out2: List<&2, U32>, -rest: List<&2, Bool>> is Data:
  # 3.2.4, BTYPE 00: skip to the next byte boundary (the bits read so far
  # and the bits left are whole bytes, so the boundary is where the bits
  # left are a multiple of 8), then LEN, NLEN (LEN's ones' complement) and
  # LEN bytes, copied to the output
  Stored{b1: List<&2, Bool>, t: Bits<2n, bits, 0, b1>, pad: List<&2, Bool>, b2: List<&2, Bool>, hp: {b1 == List.append(&2, Bool, pad, b2) : List<&2, Bool>}, hpl: {Nat.is_lt(List.length(&2, Bool, pad), 8n) == True{} : Bool}, ha: {Nat.mod(List.length(&2, Bool, b2), 8n) == 0n : Nat}, len: U32, b3: List<&2, Bool>, l: Bits<16n, b2, len, b3>, nlen: U32, b4: List<&2, Bool>, nl: Bits<16n, b3, nlen, b4>, hn: {nlen == U32.xor(len, 65535) : U32}, ys: List<&2, U32>, hyb: {is_bytes(ys) == True{} : Bool}, hyl: {List.length(&2, U32, ys) == U32.to_nat(len) : Nat}, hy: {b4 == List.append(&2, Bool, bits_of(ys), rest) : List<&2, Bool>}, ho: {out2 == List.append(&2, U32, out, ys) : List<&2, U32>}}
  # 3.2.6, BTYPE 01: compressed with the fixed codes
  Fixed{b1: List<&2, Bool>, t: Bits<2n, bits, 1, b1>, k: Codes<FIXED_LL(), FIXED_DL(), out, b1, out2, rest>}
  # 3.2.7, BTYPE 10: compressed with dynamic codes: HLIT (5 bits, 257 +
  # HLIT literal/length codes, at most 286), HDIST (5 bits, 1 + HDIST
  # distance codes), HCLEN (4 bits, 4 + HCLEN code length code lengths of 3
  # bits each, in CL_ORDER), then the HLIT + 257 + HDIST + 1 code lengths
  # (repeats may run from one code into the other, not past the end), then
  # the compressed data; each of the three codes must be usable
  Dynamic{b1: List<&2, Bool>, t: Bits<2n, bits, 2, b1>, hlit: U32, b2: List<&2, Bool>, h1: Bits<5n, b1, hlit, b2>, hr: {U32.is_le(hlit, 29) == True{} : Bool}, hdist: U32, b3: List<&2, Bool>, h2: Bits<5n, b2, hdist, b3>, hclen: U32, b4: List<&2, Bool>, h3: Bits<4n, b3, hclen, b4>, cs: List<&2, U32>, b5: List<&2, Bool>, h4: Fields<3n, U32.to_nat((hclen + 4 : U32)), b4, cs, b5>, hk: {code_ok(cl_lengths(cs)) == True{} : Bool}, ls: List<&2, U32>, b6: List<&2, Bool>, h5: Lens<cl_lengths(cs), None{}, b5, ls, b6>, hn: {List.length(&2, U32, ls) == U32.to_nat((hlit + 258 + hdist : U32)) : Nat}, hl: {code_ok(List.take(&2, U32, ls, U32.to_nat((hlit + 257 : U32)))) == True{} : Bool}, hd: {code_ok(List.drop(&2, U32, ls, U32.to_nat((hlit + 257 : U32)))) == True{} : Bool}, k: Codes<List.take(&2, U32, ls, U32.to_nat((hlit + 257 : U32))), List.drop(&2, U32, ls, U32.to_nat((hlit + 257 : U32))), out, b6, out2, rest>}
  # BTYPE 11 is an error: no constructor

# 3.2.3: `Blocks<out, bits, out2, rest>`: bits begins with blocks up to and
# including the one whose BFINAL bit is 1, then rest
type Blocks<-out: List<&2, U32>, -bits: List<&2, Bool>, -out2: List<&2, U32>, -rest: List<&2, Bool>> is Data:
  Last{b1: List<&2, Bool>, f: Bits<1n, bits, 1, b1>, blk: Block<out, b1, out2, rest>}
  More{b1: List<&2, Bool>, f: Bits<1n, bits, 0, b1>, mid: List<&2, U32>, b2: List<&2, Bool>, blk: Block<out, b1, mid, b2>, k: Blocks<mid, b2, out2, rest>}

# `Inflate<bytes, out, tail>`: bytes begins with a DEFLATE stream, the
# first n of them, that decodes to out; the final block ends in the last of
# those n bytes (the rest of its bits, pad, are ignored); tail is the bytes
# after it
type Inflate<-bytes: List<&2, U32>, -out: List<&2, U32>, -tail: List<&2, U32>> is Data:
  Inflate{n: Nat, hb: {is_bytes(List.take(&2, U32, bytes, n)) == True{} : Bool}, pad: List<&2, Bool>, bl: Blocks<[], bits_of(List.take(&2, U32, bytes, n)), out, pad>, hp: {Nat.is_lt(List.length(&2, Bool, pad), 8n) == True{} : Bool}, ht: {tail == List.drop(&2, U32, bytes, n) : List<&2, U32>}}
