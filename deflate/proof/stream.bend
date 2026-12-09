# The DEFLATE stream (RFC 1951) as Data: tokens, blocks, the bytes they
# produce (sem) and the bits that carry them (enc). The decoder half of the
# proof shows inflate reads enc back as sem; the encoder half shows compress
# writes enc of blocks whose sem is its input. See PROOF-PLAN.md.
import Base
import ./spec.bend as S
import ../deflate.bend as D

# Tokens
# ------
# a literal byte, or a copy given as DEFLATE carries it: its length code
# (0..28, symbol 257 + lc) with the extra bits above the code's base, and
# its distance code (0..29) with its extra bits. The bases and extra bit
# counts are the decoder's (proof/tables.bend checks them against RFC 1951).
type Tk is Data:
  TL{b: U32}
  TC{lc: U32, lx: U32, dc: U32, dx: U32}

def tlen(+lc: U32, +lx: U32) -> Nat:
  Nat.add(U32.to_nat(D.len_base(lc)), U32.to_nat(lx))

def tdist(+dc: U32, +dx: U32) -> Nat:
  Nat.add(U32.to_nat(D.dist_base(dc)), U32.to_nat(dx))

# The bytes so far, most recent first: a copy at distance d repeats the
# byte d back, one byte at a time (an overlap repeats the run)
def back(+h: List<&2, U32>, +d: Nat) -> U32:
  match h:
    case Nil{}:
      0
    case Con{+x, +t}:
      match d:
        case 0n:
          0
        case 1n:
          x
        case 2n+(+e):
          back(t, 1n+e)

def rep(n: Nat, +d: Nat, +h: List<&2, U32>) -> List<&2, U32>:
  match n:
    case 0n:
      h
    case 1n+(+p):
      rep(p, d, Con{back(h, d), h})

def tsem(+ts: List<&2, Tk>, +h: List<&2, U32>) -> List<&2, U32>:
  match ts:
    case Nil{}:
      h
    case Con{+t, +r}:
      match t:
        case TL{+b}:
          tsem(r, Con{b, h})
        case TC{+lc, +lx, +dc, +dx}:
          tsem(r, rep(tlen(lc, lx), tdist(dc, dx), h))

# bs onto h, most recent first
def onto(+bs: List<&2, U32>, +h: List<&2, U32>) -> List<&2, U32>:
  match bs:
    case Nil{}:
      h
    case Con{+b, +t}:
      onto(t, Con{b, h})

# Blocks
# ------

# a run-length token of a dynamic header: symbol 0..18 and its extra bits
type Rt is Data:
  Rt{sym: U32, ex: U32}

def rbits(+s: U32) -> Nat:
  U32.to_nat(D.pick(U32.is_eq(s, 16), 2, D.pick(U32.is_eq(s, 17), 3, D.pick(U32.is_eq(s, 18), 7, 0))))

# stored bytes; fixed codes over tokens; dynamic codes: HLIT nlit literal/
# length lengths and HDIST ndist distance lengths (lit, dst), carried as
# the run-length tokens rle under the code-length code whose 19 lengths are
# cl (in symbol order; ncl of them go out, in cl_order)
type Blk is Data:
  BS{bs: List<&2, U32>}
  BF{ts: List<&2, Tk>}
  BD{nlit: Nat, ndist: Nat, ncl: Nat, cl: List<&2, Nat>, rle: List<&2, Rt>, lit: List<&2, Nat>, dst: List<&2, Nat>, ts: List<&2, Tk>}

# a block and its BFINAL bit
type Fb is Data:
  Fb{fin: Bool, b: Blk}

def bsem(+b: Blk, +h: List<&2, U32>) -> List<&2, U32>:
  match b:
    case BS{+bs}:
      onto(bs, h)
    case BF{+ts}:
      tsem(ts, h)
    case BD{+nl, +nd, +nc, +cl, +rle, +lit, +dst, +ts}:
      tsem(ts, h)

# the stream's bytes after h, most recent first
def sem(+fs: List<&2, Fb>, +h: List<&2, U32>) -> List<&2, U32>:
  match fs:
    case Nil{}:
      h
    case Con{+f, +r}:
      match f:
        case Fb{+fin, +b}:
          sem(r, bsem(b, h))

# Bits
# ----

# RFC 1951's fixed codes
def fix_l(+i: Nat) -> Nat:
  Bool.pick(Nat, Nat.is_lt(i, 144n), 8n, Bool.pick(Nat, Nat.is_lt(i, 256n), 9n, Bool.pick(Nat, Nat.is_lt(i, 280n), 7n, 8n)))

def fix_go(n: Nat, +i: Nat) -> List<&2, Nat>:
  match n:
    case 0n:
      []
    case 1n+(+p):
      Con{fix_l(i), fix_go(p, 1n+i)}

def fixlit() -> List<&2, Nat>:
  fix_go(288n, 0n)

def fives(+l: List<&2, Nat>) -> List<&2, Nat>:
  match l:
    case Nil{}:
      []
    case Con{+h, +t}:
      Con{5n, fives(t)}

def fixdst() -> List<&2, Nat>:
  fives(fix_go(30n, 0n))

def enct(+lit: List<&2, Nat>, +dst: List<&2, Nat>, +t: Tk) -> List<&2, Bool>:
  match t:
    case TL{+b}:
      S.hbits(lit, U32.to_nat(b))
    case TC{+lc, +lx, +dc, +dx}:
      S.app(S.hbits(lit, Nat.add(257n, U32.to_nat(lc))), S.app(S.bitsn(U32.to_nat(D.len_extra(lc)), lx), S.app(S.hbits(dst, U32.to_nat(dc)), S.bitsn(U32.to_nat(D.dist_extra(dc)), dx))))

# the tokens, then the end of block
def encts(+lit: List<&2, Nat>, +dst: List<&2, Nat>, +ts: List<&2, Tk>) -> List<&2, Bool>:
  match ts:
    case Nil{}:
      S.hbits(lit, 256n)
    case Con{+t, +r}:
      S.app(enct(lit, dst, t), encts(lit, dst, r))

def encr(+cl: List<&2, Nat>, +rs: List<&2, Rt>) -> List<&2, Bool>:
  match rs:
    case Nil{}:
      []
    case Con{+r, +t}:
      match r:
        case Rt{+s, +x}:
          S.app(S.app(S.hbits(cl, U32.to_nat(s)), S.bitsn(rbits(s), x)), encr(cl, t))

# the first k code-length lengths in cl_order, three bits each
def enccl(k: Nat, +i: Nat, +cl: List<&2, Nat>) -> List<&2, Bool>:
  match k:
    case 0n:
      []
    case 1n+(+p):
      S.app(S.bitsn(3n, U32.from_nat(S.nth(cl, U32.to_nat(D.cl_order(U32.from_nat(i)))))), enccl(p, 1n+i, cl))

# zeros from bit offset o (mod 8) to the next byte boundary
def pad(+o: Nat) -> Nat:
  Nat.sub(7n, Nat.mod(Nat.add(o, 7n), 8n))

def lenb(+bs: List<&2, U32>) -> Nat:
  match bs:
    case Nil{}:
      0n
    case Con{+b, +t}:
      1n+lenb(t)

# a block's bits from bit offset o
def encb(+fin: Bool, +o: Nat, +b: Blk) -> List<&2, Bool>:
  match b:
    case BS{+bs}:
      +n = lenb(bs)
      S.app([fin, False{}, False{}], S.app(S.zeros(pad(Nat.add(o, 3n))), S.app(S.bitsn(16n, U32.from_nat(n)), S.app(S.bitsn(16n, U32.xor(U32.from_nat(n), 65535)), S.bbits(bs)))))
    case BF{+ts}:
      S.app([fin, True{}, False{}], encts(fixlit(), fixdst(), ts))
    case BD{+nl, +nd, +nc, +cl, +rle, +lit, +dst, +ts}:
      S.app([fin, False{}, True{}], S.app(S.bitsn(5n, U32.from_nat(Nat.sub(nl, 257n))), S.app(S.bitsn(5n, U32.from_nat(Nat.sub(nd, 1n))), S.app(S.bitsn(4n, U32.from_nat(Nat.sub(nc, 4n))), S.app(enccl(nc, 0n, cl), S.app(encr(cl, rle), encts(lit, dst, ts)))))))



# the stream's bits from bit offset o
def enc(+fs: List<&2, Fb>, +o: Nat) -> List<&2, Bool>:
  match fs:
    case Nil{}:
      []
    case Con{+f, +r}:
      match f:
        case Fb{+fin, +b}:
          S.app(encb(fin, o, b), enc(r, Nat.add(o, S.blen(encb(fin, o, b)))))

# Any padding
# -----------
# enc writes a stored block's padding as zeros; a stream may hold any bits
# there (RFC 1951 3.2.4, SPEC.bend's Stored). encp is enc with the padding
# bits of each block taken from ps (one entry per block, used by stored
# blocks only); padsok says each stored block's entry is as long as pad.
# The offsets are enc's, so encp(fs, zps(fs, o), o) is enc(fs, o).

def hdP(+ps: List<&2, List<&2, Bool>>) -> List<&2, Bool>:
  match ps:
    case Nil{}:
      []
    case Con{+p, +q}:
      p

def tlP(+ps: List<&2, List<&2, Bool>>) -> List<&2, List<&2, Bool>>:
  match ps:
    case Nil{}:
      []
    case Con{+p, +q}:
      q

# a block's bits with padding p (a stored block's; the others have none)
def encbp(+fin: Bool, +o: Nat, +b: Blk, +p: List<&2, Bool>) -> List<&2, Bool>:
  match b:
    case BS{+bs}:
      +n = lenb(bs)
      S.app([fin, False{}, False{}], S.app(p, S.app(S.bitsn(16n, U32.from_nat(n)), S.app(S.bitsn(16n, U32.xor(U32.from_nat(n), 65535)), S.bbits(bs)))))
    case BF{+ts}:
      encb(fin, o, BF{ts})
    case BD{+nl, +nd, +nc, +cl, +rle, +lit, +dst, +ts}:
      encb(fin, o, BD{nl, nd, nc, cl, rle, lit, dst, ts})

def encp(+fs: List<&2, Fb>, +ps: List<&2, List<&2, Bool>>, +o: Nat) -> List<&2, Bool>:
  match fs:
    case Nil{}:
      []
    case Con{+f, +r}:
      match f:
        case Fb{+fin, +b}:
          S.app(encbp(fin, o, b, hdP(ps)), encp(r, tlP(ps), Nat.add(o, S.blen(encb(fin, o, b)))))

def pok(+b: Blk, +o: Nat, +p: List<&2, Bool>) -> Bool:
  match b:
    case BS{+bs}:
      Nat.is_eq(S.blen(p), pad(Nat.add(o, 3n)))
    case BF{+ts}:
      True{}
    case BD{+nl, +nd, +nc, +cl, +rle, +lit, +dst, +ts}:
      True{}

def padsok(+fs: List<&2, Fb>, +ps: List<&2, List<&2, Bool>>, +o: Nat) -> Bool:
  match fs:
    case Nil{}:
      True{}
    case Con{+f, +r}:
      match f:
        case Fb{+fin, +b}:
          Bool.and(pok(b, o, hdP(ps)), padsok(r, tlP(ps), Nat.add(o, S.blen(encb(fin, o, b)))))

# enc's paddings
def zpb(+o: Nat, +b: Blk) -> List<&2, Bool>:
  match b:
    case BS{+bs}:
      S.zeros(pad(Nat.add(o, 3n)))
    case BF{+ts}:
      []
    case BD{+nl, +nd, +nc, +cl, +rle, +lit, +dst, +ts}:
      []

def zps(+fs: List<&2, Fb>, +o: Nat) -> List<&2, List<&2, Bool>>:
  match fs:
    case Nil{}:
      []
    case Con{+f, +r}:
      match f:
        case Fb{+fin, +b}:
          Con{zpb(o, b), zps(r, Nat.add(o, S.blen(encb(fin, o, b))))}

# What SPEC.bend asks beyond the decoder
# --------------------------------------
# The decoder reads a little more than RFC 1951 allows; SPEC.bend follows
# the RFC. A block's extra conditions (bx, part of decoder.bend's okb): no
# length code 284 with extra bits 31 (length 258 is code 285), at most 286
# literal/length lengths (HLIT <= 29), and the run-length tokens not
# opening with repeat code 16 (there is no previous length yet).

def tkx(+t: Tk) -> Bool:
  match t:
    case TL{+b}:
      True{}
    case TC{+lc, +lx, +dc, +dx}:
      Bool.not(Bool.and(U32.is_eq(lc, 27), U32.is_eq(lx, 31)))

def tsx(+ts: List<&2, Tk>) -> Bool:
  match ts:
    case Nil{}:
      True{}
    case Con{+t, +q}:
      Bool.and(tkx(t), tsx(q))

def r16(+rle: List<&2, Rt>) -> Bool:
  match rle:
    case Nil{}:
      True{}
    case Con{+t, +q}:
      match t:
        case Rt{+s, +x}:
          Bool.not(U32.is_eq(s, 16))

def bx(+b: Blk) -> Bool:
  match b:
    case BS{+bs}:
      True{}
    case BF{+ts}:
      tsx(ts)
    case BD{+nl, +nd, +nc, +cl, +rle, +lit, +dst, +ts}:
      Bool.and(Nat.is_lt(nl, 287n), Bool.and(r16(rle), tsx(ts)))

# "A" under the fixed codes is the bytes 73 04 00 (zlib's raw deflate)
def ex.fixed() -> {S.app(enc([Fb{True{}, BF{[TL{65}]}}], 0n), S.zeros(6n)) == S.bbits([115, 4, 0]) : List<&2, Bool>}:
  {==}

# "hi" stored is 01 02 00 fd ff 68 69
def ex.stored() -> {enc([Fb{True{}, BS{[104, 105]}}], 0n) == S.bbits([1, 2, 0, 253, 255, 104, 105]) : List<&2, Bool>}:
  {==}
