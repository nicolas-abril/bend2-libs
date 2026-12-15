# What the parallel decoder's lemmas talk about, on top of gralha-deflate's
# SPEC.bend (PAR-PLAN.md): a run of non-final blocks, the resolution of
# window markers, which values are valid markers, and the CRC of zero
# bytes. Definitions only: no decoder, no proofs.
import Base
import ../deflate/SPEC.bend as S
import ../crc32/crc32.bend as Crc32
import ../gzip-frame/SPEC.bend as G
import ./planes.bend as Pl

# Runs of blocks
# --------------

# `Run<out, bits, out2, rest>`: bits begins with zero or more blocks whose
# BFINAL bit is 0, then rest; out is the output before them, out2 after.
# A decoder that stops at a block boundary has read such a run.
type Run<-out: List<&2, U32>, -bits: List<&2, Bool>, -out2: List<&2, U32>, -rest: List<&2, Bool>> is Data:
  RNil{ho: {out == out2 : List<&2, U32>}, hb: {bits == rest : List<&2, Bool>}}
  RCon{b1: List<&2, Bool>, f: S.Bits<1n, bits, 0, b1>, mid: List<&2, U32>, b2: List<&2, Bool>, blk: S.Block<out, b1, mid, b2>, k: Run<mid, b2, out2, rest>}

# how many blocks a run has
def rlen(-out: List<&2, U32>, -bits: List<&2, Bool>, -out2: List<&2, U32>, -rest: List<&2, Bool>, r: Run<out, bits, out2, rest>) -> Nat:
  match r:
    case RNil{+ho, +hb}:
      0n
    case RCon{+b1, +f, +mid, +b2, +blk, +k}:
      1n+rlen(mid, b2, out2, rest, k)

# how many non-final blocks come before the final one
def more(-out: List<&2, U32>, -bits: List<&2, Bool>, -out2: List<&2, U32>, -rest: List<&2, Bool>, v: S.Blocks<out, bits, out2, rest>) -> Nat:
  match v:
    case S.Last{+b1, +f, +blk}:
      0n
    case S.More{+b1, +f, +mid, +b2, +blk, +k}:
      1n+more(mid, b2, out2, rest, k)

# `Split<out, bits, out2, rest, n>`: blocks cut after their first n
# blocks: a run of n non-final blocks to (mid, b2), then the rest
type Split<-out: List<&2, U32>, -bits: List<&2, Bool>, -out2: List<&2, U32>, -rest: List<&2, Bool>, -n: Nat> is Data:
  Split{mid: List<&2, U32>, b2: List<&2, Bool>, r: Run<out, bits, mid, b2>, hn: {rlen(out, bits, mid, b2, r) == n : Nat}, k: S.Blocks<mid, b2, out2, rest>}

# `Grow<out, out2>`: out2 is out followed by more
type Grow<-out: List<&2, U32>, -out2: List<&2, U32>> is Data:
  Grow{y: List<&2, U32>, e: {out2 == List.append(&2, U32, out, y) : List<&2, U32>}}

# `WinB<h, out, bits, out2, rest>` (and WinR for runs): what was decoded
# after the history h ++ out is h followed by blocks decoded after out
# alone
type WinB<-h: List<&2, U32>, -out: List<&2, U32>, -bits: List<&2, Bool>, -out2: List<&2, U32>, -rest: List<&2, Bool>> is Data:
  WinB{y: List<&2, U32>, k: S.Blocks<out, bits, y, rest>, e: {out2 == List.append(&2, U32, h, y) : List<&2, U32>}}

type WinR<-h: List<&2, U32>, -out: List<&2, U32>, -bits: List<&2, Bool>, -out2: List<&2, U32>, -rest: List<&2, Bool>> is Data:
  WinR{y: List<&2, U32>, k: Run<out, bits, y, rest>, e: {out2 == List.append(&2, U32, h, y) : List<&2, U32>}}

# Window markers
# --------------
# A speculative decode does not know the 32 KiB before its start. It
# decodes after marker values instead: 256 + k stands for byte k of the
# unknown window w. res(w, x) is what x stands for: a byte stands for
# itself.
def res.if(+w: List<&2, U32>, +x: U32, c: Bool) -> U32:
  match c:
    case True{}:
      x
    case False{}:
      S.at(w, Nat.sub(U32.to_nat(x), 256n))

def res(+w: List<&2, U32>, +x: U32) -> U32:
  res.if(w, x, U32.is_lt(x, 256))

def rmap(+w: List<&2, U32>, xs: List<&2, U32>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{x, t}:
      Con{res(w, x), rmap(w, t)}

# `SubB<w, m, bits, o2, rest>` (and SubR for runs): blocks decoded after
# history m (markers, say) whose output o2 is what they stand for
type SubB<-w: List<&2, U32>, -m: List<&2, U32>, -bits: List<&2, Bool>, -o2: List<&2, U32>, -rest: List<&2, Bool>> is Data:
  SubB{m2: List<&2, U32>, k: S.Blocks<m, bits, m2, rest>, e: {rmap(w, m2) == o2 : List<&2, U32>}}

type SubR<-w: List<&2, U32>, -m: List<&2, U32>, -bits: List<&2, Bool>, -o2: List<&2, U32>, -rest: List<&2, Bool>> is Data:
  SubR{m2: List<&2, U32>, k: Run<m, bits, m2, rest>, e: {rmap(w, m2) == o2 : List<&2, U32>}}

# the markers 256 + i, ..., 256 + i + n - 1, counting from c = 256 + i
def marks_go(n: Nat, +c: U32) -> List<&2, U32>:
  match n:
    case 0n:
      []
    case 1n+k:
      Con{c, marks_go(k, (c + 1 : U32))}

# the n markers of a window of n bytes: 256, ..., 255 + n
def marks(n: Nat) -> List<&2, U32>:
  marks_go(n, 256)

# A window with only v valid bytes (a member began v bytes back) leaves
# the markers below lo = 256 + 32768 - v without meaning. ok(lo, x): x is
# a byte or a marker at or past lo.
def ok(+lo: U32, +x: U32) -> Bool:
  Bool.or(U32.is_lt(x, 256), U32.is_le(lo, x))

def allok(+lo: U32, xs: List<&2, U32>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{x, t}:
      Bool.and(ok(lo, x), allok(lo, t))

# Members
# -------

# how many members a Members derivation has
def mlen(-bytes: List<&2, U32>, -out: List<&2, U32>, -tail: List<&2, U32>, k: G.Members<bytes, out, tail>) -> Nat:
  match k:
    case G.Nomore{+hb, +ho}:
      0n
    case G.More{+o1, +rest, +m, +o2, +k2, +ho}:
      1n+mlen(rest, o2, tail, k2)

# `MSplit<bytes, out, tail, n>`: members cut after the first n: n members
# to the byte r, then the rest
type MSplit<-bytes: List<&2, U32>, -out: List<&2, U32>, -tail: List<&2, U32>, -n: Nat> is Data:
  MSplit{o1: List<&2, U32>, r: List<&2, U32>, k1: G.Members<bytes, o1, r>, hn: {mlen(bytes, o1, r, k1) == n : Nat}, o2: List<&2, U32>, k2: G.Members<r, o2, tail>, e: {out == List.append(&2, U32, o1, o2) : List<&2, U32>}}

# `Reset<bytes, h, out>`: bytes begin with a stream whose blocks, decoded
# after any history h, append out to it; out is bytes
type Reset<-bytes: List<&2, U32>, -h: List<&2, U32>, -out: List<&2, U32>> is Data:
  Reset{n: Nat, pad: List<&2, Bool>, bl: S.Blocks<h, S.bits_of(List.take(&2, U32, bytes, n)), List.append(&2, U32, h, out), pad>, hb: {S.is_bytes(out) == True{} : Bool}}

# the markers of a short window that have no meaning: none ok
def allbad(+lo: U32, xs: List<&2, U32>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{x, t}:
      Bool.and(Bool.not(ok(lo, x)), allbad(lo, t))

# CRC-32 of pieces
# ----------------
# crc_shift(n, c): the register c moved over n zero bytes (8 n steps of
# the reflected polynomial). The CRC of xs ++ ys is crc_shift(|ys|) of the
# CRC of xs, xored with the CRC of ys alone.
def crc_shift(n: Nat, +c: U32) -> U32:
  match n:
    case 0n:
      c
    case 1n+k:
      crc_shift(k, Crc32.bits(8n, c))

# Two byte planes
# ---------------
# pair.bend decodes after two byte histories, the planes of the markers
# (planes.bend): plane1/plane2 of the marker indices [0, ..., n - 1]
# (marks_go(n, 0)). Two planes stand for an element: equal planes are a
# byte, different ones the marker of index pidx, so byte pidx of w.
def plane1(xs: List<&2, U32>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{x, t}:
      Con{Pl.pl1(x), plane1(t)}

def plane2(xs: List<&2, U32>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{x, t}:
      Con{Pl.pl2(x), plane2(t)}

def res2.if(+w: List<&2, U32>, +b1: U32, +b2: U32, c: Bool) -> U32:
  match c:
    case True{}:
      b1
    case False{}:
      S.at(w, U32.to_nat(Pl.pidx(b1, b2)))

def res2(+w: List<&2, U32>, +b1: U32, +b2: U32) -> U32:
  res2.if(w, b1, b2, U32.is_eq(b1, b2))

def rmap2(+w: List<&2, U32>, a: List<&2, U32>, b: List<&2, U32>) -> List<&2, U32>:
  match a:
    case Nil{}:
      Nil{}
    case Con{x, t}:
      match b:
        case Nil{}:
          Nil{}
        case Con{y, u}:
          Con{res2(w, x, y), rmap2(w, t, u)}
