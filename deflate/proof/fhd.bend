# S5's far walk, a block header on any reader (shape only): window.bend's
# sl_head(True, ..) from a reader whose view (zero padded, any end E) has
# room for a header (sh4's S3Hg) is bad, or a phase (before a header, in a
# stored block, in a Huffman block with valid tables) with a reader whose
# view is no longer and still 33 bits or more. The slow reader reads zeros
# past the input, so the header lemmas hold however far the reader is.
# Tools: wo / OSLH (a header slice threads the output window untouched:
# sl_head on any window is sl_head on another with the window put back),
# WFXg (wslice's WFX for any view end), SSTpg (sh1's SST.p for any view end).
import Base
import ./spec.bend as S
import ./stream.bend as St
import ./rbits.bend as RB
import ./reader.bend as Rd
import ./hblock.bend as Hb
import ./hfix.bend as Hf
import ./header.bend as Hh
import ./hdyn.bend as Hd
import ./wdyn.bend as Wdy
import ./wslice.bend as Ws
import ./whuf.bend as Wh
import ./stored.bend as So
import ./sv6.bend as V6
import ./sh1.bend as Sh1
import ./sh3.bend as Sh3
import ./sh4.bend as Sh4
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../deflate.bend as D
import ../window.bend as W

# Phases and slice results
# ------------------------
# a phase the far walk can be in: before a header, in a Huffman block with
# two valid tables, in a stored block, past the end, or one of these out of
# room / input
type PK<-Q: Nat, -ph: W.Ph> is Type:
  KHead{he: {ph == W.PHead{} : W.Ph}}
  KHuf{+dl1: Nat, +Lt1: Arr.D.BT, +l1: List<&2, Nat>, +nU1: U32, +ht1: {Hb.tbv(dl1, Lt1, l1, nU1, Q) == True{} : Bool}, +dl2: Nat, +Lt2: Arr.D.BT, +l2: List<&2, Nat>, +nU2: U32, +ht2: {Hb.tbv(dl2, Lt2, l2, nU2, Q) == True{} : Bool}, he: {ph == W.PHuf{D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}} : W.Ph}}
  KSto{+left: U32, he: {ph == W.PSto{left} : W.Ph}}
  KEnd{he: {ph == W.PEnd{} : W.Ph}}
  KFull{-p: W.Ph, k: PK<Q, p>, he: {ph == W.PFull{p} : W.Ph}}
  KIn{-p: W.Ph, k: PK<Q, p>, he: {ph == W.PIn{p} : W.Ph}}

# a slice's result: stopped as invalid (PEnd, last False), or a plain
# reader whose view is at most L0 bits and 33 bits or more, in a phase:
# before a header, in a Huffman block with two valid tables, in a stored
# block, past the end, or one of these out of room (PFull) or input (PIn)
type SR<-d: Nat, -rs: List<&2, U32>, -n: U32, -E: Nat, -Q: Nat, -L0: Nat, -x: W.Wz> is Type:
  SDead{-br: D.Br, -out: Array<U32>, +pos: U32, he: {x == W.Wz{br, out, pos, W.PEnd{}, False{}} : W.Wz}}
  SHd{+r: Hb.RS, out: Array<U32>, +pos: U32, +last: Bool, +hi: {Hb.rinv(r) == True{} : Bool}, +hle: {Nat.is_lt(S.blen(Hb.rview(rs, E, r)), 1n+L0) == True{} : Bool}, +h33: {Nat.is_lt(S.blen(Hb.rview(rs, E, r)), 33n) == False{} : Bool}, he: {x == W.Wz{Hb.BR(d, rs, n, r), out, pos, W.PHead{}, last} : W.Wz}}
  SHf{+r: Hb.RS, out: Array<U32>, +pos: U32, +last: Bool, +hi: {Hb.rinv(r) == True{} : Bool}, +hle: {Nat.is_lt(S.blen(Hb.rview(rs, E, r)), 1n+L0) == True{} : Bool}, +h33: {Nat.is_lt(S.blen(Hb.rview(rs, E, r)), 33n) == False{} : Bool}, +dl1: Nat, +Lt1: Arr.D.BT, +l1: List<&2, Nat>, +nU1: U32, +ht1: {Hb.tbv(dl1, Lt1, l1, nU1, Q) == True{} : Bool}, +dl2: Nat, +Lt2: Arr.D.BT, +l2: List<&2, Nat>, +nU2: U32, +ht2: {Hb.tbv(dl2, Lt2, l2, nU2, Q) == True{} : Bool}, he: {x == W.Wz{Hb.BR(d, rs, n, r), out, pos, W.PHuf{D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}}, last} : W.Wz}}
  SSt{+r: Hb.RS, out: Array<U32>, +pos: U32, +last: Bool, +hi: {Hb.rinv(r) == True{} : Bool}, +hle: {Nat.is_lt(S.blen(Hb.rview(rs, E, r)), 1n+L0) == True{} : Bool}, +h33: {Nat.is_lt(S.blen(Hb.rview(rs, E, r)), 33n) == False{} : Bool}, +left: U32, he: {x == W.Wz{Hb.BR(d, rs, n, r), out, pos, W.PSto{left}, last} : W.Wz}}
  SEd{+r: Hb.RS, out: Array<U32>, +pos: U32, +last: Bool, +hi: {Hb.rinv(r) == True{} : Bool}, +hle: {Nat.is_lt(S.blen(Hb.rview(rs, E, r)), 1n+L0) == True{} : Bool}, +h33: {Nat.is_lt(S.blen(Hb.rview(rs, E, r)), 33n) == False{} : Bool}, he: {x == W.Wz{Hb.BR(d, rs, n, r), out, pos, W.PEnd{}, last} : W.Wz}}
  SFu{+r: Hb.RS, out: Array<U32>, +pos: U32, +last: Bool, +hi: {Hb.rinv(r) == True{} : Bool}, +hle: {Nat.is_lt(S.blen(Hb.rview(rs, E, r)), 1n+L0) == True{} : Bool}, +h33: {Nat.is_lt(S.blen(Hb.rview(rs, E, r)), 33n) == False{} : Bool}, -p: W.Ph, k: PK<Q, p>, he: {x == W.Wz{Hb.BR(d, rs, n, r), out, pos, W.PFull{p}, last} : W.Wz}}
  SIn{+r: Hb.RS, out: Array<U32>, +pos: U32, +last: Bool, +hi: {Hb.rinv(r) == True{} : Bool}, +hle: {Nat.is_lt(S.blen(Hb.rview(rs, E, r)), 1n+L0) == True{} : Bool}, +h33: {Nat.is_lt(S.blen(Hb.rview(rs, E, r)), 33n) == False{} : Bool}, -p: W.Ph, k: PK<Q, p>, he: {x == W.Wz{Hb.BR(d, rs, n, r), out, pos, W.PIn{p}, last} : W.Wz}}

def SR.tr(-d: Nat, -rs: List<&2, U32>, -n: U32, -E: Nat, -Q: Nat, -L0: Nat, -x: W.Wz, -y: W.Wz, +q: {x == y : W.Wz}, h: SR<d, rs, n, E, Q, L0, y>) -> SR<d, rs, n, E, Q, L0, x>:
  match h:
    case SDead{br, out, +pos, he}:
      SDead{br, out, pos, Equal.trans(W.Wz, x, y, W.Wz{br, out, pos, W.PEnd{}, False{}}, q, he)}
    case SHd{+r, out, +pos, +last, +hi, +hle, +h33, he}:
      SHd{r, out, pos, last, hi, hle, h33, Equal.trans(W.Wz, x, y, W.Wz{Hb.BR(d, rs, n, r), out, pos, W.PHead{}, last}, q, he)}
    case SHf{+r, out, +pos, +last, +hi, +hle, +h33, +dl1, +Lt1, +l1, +nU1, +ht1, +dl2, +Lt2, +l2, +nU2, +ht2, he}:
      SHf{r, out, pos, last, hi, hle, h33, dl1, Lt1, l1, nU1, ht1, dl2, Lt2, l2, nU2, ht2, Equal.trans(W.Wz, x, y, W.Wz{Hb.BR(d, rs, n, r), out, pos, W.PHuf{D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}}, last}, q, he)}
    case SSt{+r, out, +pos, +last, +hi, +hle, +h33, +left, he}:
      SSt{r, out, pos, last, hi, hle, h33, left, Equal.trans(W.Wz, x, y, W.Wz{Hb.BR(d, rs, n, r), out, pos, W.PSto{left}, last}, q, he)}
    case SEd{+r, out, +pos, +last, +hi, +hle, +h33, he}:
      SEd{r, out, pos, last, hi, hle, h33, Equal.trans(W.Wz, x, y, W.Wz{Hb.BR(d, rs, n, r), out, pos, W.PEnd{}, last}, q, he)}
    case SFu{+r, out, +pos, +last, +hi, +hle, +h33, p, k, he}:
      SFu{r, out, pos, last, hi, hle, h33, p, k, Equal.trans(W.Wz, x, y, W.Wz{Hb.BR(d, rs, n, r), out, pos, W.PFull{p}, last}, q, he)}
    case SIn{+r, out, +pos, +last, +hi, +hle, +h33, p, k, he}:
      SIn{r, out, pos, last, hi, hle, h33, p, k, Equal.trans(W.Wz, x, y, W.Wz{Hb.BR(d, rs, n, r), out, pos, W.PIn{p}, last}, q, he)}

# a larger bound
def SR.w(+d: Nat, +rs: List<&2, U32>, +n: U32, +E: Nat, -Q: Nat, +L0: Nat, +L1: Nat, +hL: {Nat.is_lt(L0, 1n+L1) == True{} : Bool}, -x: W.Wz, h: SR<d, rs, n, E, Q, L0, x>) -> SR<d, rs, n, E, Q, L1, x>:
  match h:
    case SDead{br, out, +pos, he}:
      SDead{br, out, pos, he}
    case SHd{+r, out, +pos, +last, +hi, +hle, +h33, he}:
      SHd{r, out, pos, last, hi, Nt.lelt(S.blen(Hb.rview(rs, E, r)), L0, 1n+L1, hle, hL), h33, he}
    case SHf{+r, out, +pos, +last, +hi, +hle, +h33, +dl1, +Lt1, +l1, +nU1, +ht1, +dl2, +Lt2, +l2, +nU2, +ht2, he}:
      SHf{r, out, pos, last, hi, Nt.lelt(S.blen(Hb.rview(rs, E, r)), L0, 1n+L1, hle, hL), h33, dl1, Lt1, l1, nU1, ht1, dl2, Lt2, l2, nU2, ht2, he}
    case SSt{+r, out, +pos, +last, +hi, +hle, +h33, +left, he}:
      SSt{r, out, pos, last, hi, Nt.lelt(S.blen(Hb.rview(rs, E, r)), L0, 1n+L1, hle, hL), h33, left, he}
    case SEd{+r, out, +pos, +last, +hi, +hle, +h33, he}:
      SEd{r, out, pos, last, hi, Nt.lelt(S.blen(Hb.rview(rs, E, r)), L0, 1n+L1, hle, hL), h33, he}
    case SFu{+r, out, +pos, +last, +hi, +hle, +h33, p, k, he}:
      SFu{r, out, pos, last, hi, Nt.lelt(S.blen(Hb.rview(rs, E, r)), L0, 1n+L1, hle, hL), h33, p, k, he}
    case SIn{+r, out, +pos, +last, +hi, +hle, +h33, p, k, he}:
      SIn{r, out, pos, last, hi, Nt.lelt(S.blen(Hb.rview(rs, E, r)), L0, 1n+L1, hle, hL), h33, p, k, he}

# a phase PK as a slice result
def PKSR(+d: Nat, +rs: List<&2, U32>, +n: U32, +E: Nat, -Q: Nat, +L0: Nat, -ph: W.Ph, k: PK<Q, ph>, +r: Hb.RS, out: Array<U32>, +pos: U32, +last: Bool, +hi: {Hb.rinv(r) == True{} : Bool}, +hle: {Nat.is_lt(S.blen(Hb.rview(rs, E, r)), 1n+L0) == True{} : Bool}, +h33: {Nat.is_lt(S.blen(Hb.rview(rs, E, r)), 33n) == False{} : Bool}) -> SR<d, rs, n, E, Q, L0, W.Wz{Hb.BR(d, rs, n, r), out, pos, ph, last}>:
  match k:
    case KHead{he}:
      SHd{r, out, pos, last, hi, hle, h33, Equal.cong(W.Ph, W.Wz, f => W.Wz{Hb.BR(d, rs, n, r), out, pos, f, last}, ph, W.PHead{}, he)}
    case KHuf{+dl1, +Lt1, +l1, +nU1, +ht1, +dl2, +Lt2, +l2, +nU2, +ht2, he}:
      SHf{r, out, pos, last, hi, hle, h33, dl1, Lt1, l1, nU1, ht1, dl2, Lt2, l2, nU2, ht2, Equal.cong(W.Ph, W.Wz, f => W.Wz{Hb.BR(d, rs, n, r), out, pos, f, last}, ph, W.PHuf{D.Hs{Hb.RHF(Lt1, l1, nU1, False{}), Hb.RHF(Lt2, l2, nU2, True{})}}, he)}
    case KSto{+left, he}:
      SSt{r, out, pos, last, hi, hle, h33, left, Equal.cong(W.Ph, W.Wz, f => W.Wz{Hb.BR(d, rs, n, r), out, pos, f, last}, ph, W.PSto{left}, he)}
    case KEnd{he}:
      SEd{r, out, pos, last, hi, hle, h33, Equal.cong(W.Ph, W.Wz, f => W.Wz{Hb.BR(d, rs, n, r), out, pos, f, last}, ph, W.PEnd{}, he)}
    case KFull{p, k2, he}:
      SFu{r, out, pos, last, hi, hle, h33, p, k2, Equal.cong(W.Ph, W.Wz, f => W.Wz{Hb.BR(d, rs, n, r), out, pos, f, last}, ph, W.PFull{p}, he)}
    case KIn{p, k2, he}:
      SIn{r, out, pos, last, hi, hle, h33, p, k2, Equal.cong(W.Ph, W.Wz, f => W.Wz{Hb.BR(d, rs, n, r), out, pos, f, last}, ph, W.PIn{p}, he)}

# Lengths
# -------
# a suffix is no longer
def SUF(+a: List<&2, Bool>, +b: List<&2, Bool>) -> {Nat.is_lt(S.blen(b), 1n+S.blen(S.app(a, b))) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(S.blen(b), 1n+S.blen(S.app(a, b))), Nat.is_lt(S.blen(b), 1n+Nat.add(S.blen(a), S.blen(b))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(S.blen(b), 1n+z), S.blen(S.app(a, b)), Nat.add(S.blen(a), S.blen(b)), RB.app.len(a, b)), Nt.le.addl(S.blen(a), S.blen(b)))

# V == a ++ b: |b| <= |V|
def SUFE(+V: List<&2, Bool>, +a: List<&2, Bool>, +b: List<&2, Bool>, +e: {V == S.app(a, b) : List<&2, Bool>}) -> {Nat.is_lt(S.blen(b), 1n+S.blen(V)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(S.blen(b), 1n+S.blen(V)), Nat.is_lt(S.blen(b), 1n+S.blen(S.app(a, b))), True{}, Equal.cong(List<&2, Bool>, Bool, z => Nat.is_lt(S.blen(b), 1n+S.blen(z)), V, S.app(a, b), e), SUF(a, b))

# a <= b <= c
def LE3(+a: Nat, +b: Nat, +c: Nat, +h1: {Nat.is_lt(a, 1n+b) == True{} : Bool}, +h2: {Nat.is_lt(b, 1n+c) == True{} : Bool}) -> {Nat.is_lt(a, 1n+c) == True{} : Bool}:
  Nt.lelt(a, b, 1n+c, h1, h2)

# V == bitsn(k, X) ++ R: |V| = k + |R|
def KL(+V: List<&2, Bool>, +k: Nat, +X: U32, +R: List<&2, Bool>, +e: {V == S.app(S.bitsn(k, X), R) : List<&2, Bool>}) -> {S.blen(V) == Nat.add(k, S.blen(R)) : Nat}:
  Equal.trans(Nat, S.blen(V), S.blen(S.app(S.bitsn(k, X), R)), Nat.add(k, S.blen(R)), Equal.cong(List<&2, Bool>, Nat, z => S.blen(z), V, S.app(S.bitsn(k, X), R), e),
    Equal.trans(Nat, S.blen(S.app(S.bitsn(k, X), R)), Nat.add(S.blen(S.bitsn(k, X)), S.blen(R)), Nat.add(k, S.blen(R)), RB.app.len(S.bitsn(k, X), R), Equal.cong(Nat, Nat, z => Nat.add(z, S.blen(R)), S.blen(S.bitsn(k, X)), k, RB.bits.len(k, X))))

# the predecessor
def pr(+n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+(+p):
      p

# p < 8 and p + 32 + x >= 128: x >= 33
def G33(+p: Nat, +x: Nat, +hp: {Nat.is_lt(p, 8n) == True{} : Bool}, +h: {Nat.is_lt(Nat.add(p, Nat.add(16n, Nat.add(16n, x))), 128n) == False{} : Bool}) -> {Nat.is_lt(x, 33n) == False{} : Bool}:
  match p:
    case 0n:
      V6.GE.tr(x, 96n, 33n, h, {==})
    case 1n:
      V6.GE.tr(x, 95n, 33n, h, {==})
    case 2n:
      V6.GE.tr(x, 94n, 33n, h, {==})
    case 3n:
      V6.GE.tr(x, 93n, 33n, h, {==})
    case 4n:
      V6.GE.tr(x, 92n, 33n, h, {==})
    case 5n:
      V6.GE.tr(x, 91n, 33n, h, {==})
    case 6n:
      V6.GE.tr(x, 90n, 33n, h, {==})
    case 7n:
      V6.GE.tr(x, 89n, 33n, h, {==})
    case 8n+(+q):
      Nt.clash.ft({Nat.is_lt(x, 33n) == False{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(q, 0n), True{}, Equal.sym(Bool, Nat.is_lt(q, 0n), False{}, Nt.lt0(q)), hp))

# a stored block's pad (cnt % 8) is below 8 (decoder.bend's pad.hr)
def PAD8(+c3: U32) -> {Nat.is_lt(U32.to_nat(U32.mod(c3, 8)), 8n) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(U32.to_nat(U32.mod(c3, 8)), 8n), Nat.is_lt(U32.to_nat(U32.mod(c3, 8)), U32.to_nat(8)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(U32.mod(c3, 8)), z), 8n, U32.to_nat(8), Equal.sym(Nat, U32.to_nat(8), 8n, Rd.eight())), Rd.ud2(c3, 8, Rd.al.ud(c3)))

# The output window threaded through a header
# -------------------------------------------
# a state with its output window replaced
def wo(z: W.Wz, out: Array<U32>) -> W.Wz:
  match z:
    case W.Wz{br, o, pos, ph, last}:
      W.Wz{br, out, pos, ph, last}

def OGO(+empty: Bool, -br: D.Br, -out: Array<U32>, -out0: Array<U32>, +pos: U32, +len: U32, +last: Bool) -> {W.wh_go(empty, br, out, pos, len, last) == wo(W.wh_go(empty, br, out0, pos, len, last), out) : W.Wz}:
  match empty:
    case True{}:
      {==}
    case False{}:
      {==}

def ONLEN(+ok: Bool, -br: D.Br, -out: Array<U32>, -out0: Array<U32>, +pos: U32, +len: U32, +last: Bool) -> {W.wh_nlen(ok, br, out, pos, len, last) == wo(W.wh_nlen(ok, br, out0, pos, len, last), out) : W.Wz}:
  match ok:
    case True{}:
      OGO(U32.is_eq(len, 0), br, out, out0, pos, len, last)
    case False{}:
      {==}

def OLEFT(r: D.Br & U32, -out: Array<U32>, -out0: Array<U32>, +pos: U32, +len: U32, +last: Bool) -> {W.wh_left(r, out, pos, len, last) == wo(W.wh_left(r, out0, pos, len, last), out) : W.Wz}:
  match r:
    case (br, nlen):
      +nl = nlen
      ONLEN(U32.is_eq(nl, U32.xor(len, 65535)), br, out, out0, pos, len, last)

def OSTORED(r: D.Br & U32, -out: Array<U32>, -out0: Array<U32>, +pos: U32, +last: Bool) -> {W.wh_stored(r, out, pos, last) == wo(W.wh_stored(r, out0, pos, last), out) : W.Wz}:
  match r:
    case (br, len):
      +l = len
      OLEFT(D.br_bitsx(16n, br), out, out0, pos, l, last)

def OKK(+ok: Bool, -lit_lens: Array<U32>, -dist_lens: Array<U32>, -br: D.Br, +nlit: U32, +ndist: U32, -out: Array<U32>, -out0: Array<U32>, +pos: U32, +last: Bool) -> {W.wd_kk(ok, lit_lens, dist_lens, br, nlit, ndist, out, pos, last) == wo(W.wd_kk(ok, lit_lens, dist_lens, br, nlit, ndist, out0, pos, last), out) : W.Wz}:
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

def OKL2(+okl: Bool, lit_lens: Array<U32>, b: Array<U32> & Bool, -br: D.Br, +nlit: U32, +ndist: U32, -out: Array<U32>, -out0: Array<U32>, +pos: U32, +last: Bool) -> {W.wd_kl((lit_lens, okl), b, br, nlit, ndist, out, pos, last) == wo(W.wd_kl((lit_lens, okl), b, br, nlit, ndist, out0, pos, last), out) : W.Wz}:
  match b:
    case (dist_lens, okd):
      OKK(okl && okd, lit_lens, dist_lens, br, nlit, ndist, out, out0, pos, last)

def OKL(a: Array<U32> & Bool, b: Array<U32> & Bool, -br: D.Br, +nlit: U32, +ndist: U32, -out: Array<U32>, -out0: Array<U32>, +pos: U32, +last: Bool) -> {W.wd_kl(a, b, br, nlit, ndist, out, pos, last) == wo(W.wd_kl(a, b, br, nlit, ndist, out0, pos, last), out) : W.Wz}:
  match a:
    case (lit_lens, okl):
      OKL2(okl, lit_lens, b, br, nlit, ndist, out, out0, pos, last)

def ODIST(r: Array<U32> & Array<U32>, -br: D.Br, +nlit: U32, +ndist: U32, -out: Array<U32>, -out0: Array<U32>, +pos: U32, +last: Bool) -> {W.wd_dist(r, br, nlit, ndist, out, pos, last) == wo(W.wd_dist(r, br, nlit, ndist, out0, pos, last), out) : W.Wz}:
  match r:
    case (lit_lens, dist_lens):
      OKL(D.code_ok(lit_lens, nlit), D.code_ok(dist_lens, ndist), br, nlit, ndist, out, out0, pos, last)

def OTAB(r: D.Br & Array<U32>, +nlit: U32, +ndist: U32, -out: Array<U32>, -out0: Array<U32>, +pos: U32, +last: Bool) -> {W.wd_tables(r, nlit, ndist, out, pos, last) == wo(W.wd_tables(r, nlit, ndist, out0, pos, last), out) : W.Wz}:
  match r:
    case (br, lens):
      ODIST(D.split_lens(ndist, lens, Array.new(U32, 5n, 0), nlit), br, nlit, ndist, out, out0, pos, last)

def OENDC(+ok: Bool, br: D.Br, lens: Array<U32>, +nlit: U32, +ndist: U32, -out: Array<U32>, -out0: Array<U32>, +pos: U32, +last: Bool) -> {W.wd_endc(ok, br, lens, nlit, ndist, out, pos, last) == wo(W.wd_endc(ok, br, lens, nlit, ndist, out0, pos, last), out) : W.Wz}:
  match ok:
    case True{}:
      OTAB((br, lens), nlit, ndist, out, out0, pos, last)
    case False{}:
      {==}

def OEND(st: D.Dl, +nlit: U32, +ndist: U32, -out: Array<U32>, -out0: Array<U32>, +pos: U32, +last: Bool) -> {W.wd_end(st, nlit, ndist, out, pos, last) == wo(W.wd_end(st, nlit, ndist, out0, pos, last), out) : W.Wz}:
  match st:
    case D.Dl{dy, h, more}:
      match dy:
        case D.Dy{br, lens, i, n, prev}:
          +ii = i
          +nn = n
          OENDC(U32.is_eq(ii, nn), br, lens, nlit, ndist, out, out0, pos, last)

def OCLK(+ok: Bool, cl_lens: Array<U32>, br: D.Br, +nlit: U32, +ndist: U32, -out: Array<U32>, -out0: Array<U32>, +pos: U32, +last: Bool) -> {W.wd_clk(ok, cl_lens, br, nlit, ndist, out, pos, last) == wo(W.wd_clk(ok, cl_lens, br, nlit, ndist, out0, pos, last), out) : W.Wz}:
  match ok:
    case True{}:
      OEND(D.rl_loopc(U32.to_nat(((nlit + ndist : U32) + 1 : U32)), D.Dl{D.Dy{br, Array.new(U32, 9n, 0), 0, (nlit + ndist : U32), 16}, D.huf_build(cl_lens, 19, D.KP{}), True{}}), nlit, ndist, out, out0, pos, last)
    case False{}:
      {==}

def OCL(r: Array<U32> & Bool, br: D.Br, +nlit: U32, +ndist: U32, -out: Array<U32>, -out0: Array<U32>, +pos: U32, +last: Bool) -> {W.wd_cl(r, br, nlit, ndist, out, pos, last) == wo(W.wd_cl(r, br, nlit, ndist, out0, pos, last), out) : W.Wz}:
  match r:
    case (cl_lens, ok):
      OCLK(ok, cl_lens, br, nlit, ndist, out, out0, pos, last)

def OBODY(cl: D.Dy, +nlit: U32, +ndist: U32, -out: Array<U32>, -out0: Array<U32>, +pos: U32, +last: Bool) -> {W.wd_body(cl, nlit, ndist, out, pos, last) == wo(W.wd_body(cl, nlit, ndist, out0, pos, last), out) : W.Wz}:
  match cl:
    case D.Dy{br, cl_lens, i, k, prev}:
      OCL(D.code_ok(cl_lens, 19), br, nlit, ndist, out, out0, pos, last)

def OHCLEN(r: D.Br & U32, +nlit: U32, +ndist: U32, -out: Array<U32>, -out0: Array<U32>, +pos: U32, +last: Bool) -> {W.wd_hclen(r, nlit, ndist, out, pos, last) == wo(W.wd_hclen(r, nlit, ndist, out0, pos, last), out) : W.Wz}:
  match r:
    case (br, hclen):
      OBODY(D.cl_lens(U32.to_nat((hclen + 4 : U32)), D.Dy{br, Array.new(U32, 5n, 0), 0, 0, 0}), nlit, ndist, out, out0, pos, last)

def OHDIST(r: D.Br & U32, +nlit: U32, -out: Array<U32>, -out0: Array<U32>, +pos: U32, +last: Bool) -> {W.wd_hdist(r, nlit, out, pos, last) == wo(W.wd_hdist(r, nlit, out0, pos, last), out) : W.Wz}:
  match r:
    case (br, hdist):
      OHCLEN(D.br_bits(4n, br), nlit, (hdist + 1 : U32), out, out0, pos, last)

def ONLIT(+ok: Bool, br: D.Br, +hlit: U32, -out: Array<U32>, -out0: Array<U32>, +pos: U32, +last: Bool) -> {W.wd_nlit(ok, br, hlit, out, pos, last) == wo(W.wd_nlit(ok, br, hlit, out0, pos, last), out) : W.Wz}:
  match ok:
    case True{}:
      OHDIST(D.br_bits(5n, br), (hlit + 257 : U32), out, out0, pos, last)
    case False{}:
      {==}

def OHLIT(r: D.Br & U32, -out: Array<U32>, -out0: Array<U32>, +pos: U32, +last: Bool) -> {W.wd_hlit(r, out, pos, last) == wo(W.wd_hlit(r, out0, pos, last), out) : W.Wz}:
  match r:
    case (br, hlit):
      +h = hlit
      ONLIT(U32.is_lt(h, 30), br, h, out, out0, pos, last)

def ORUN(+stored: Bool, +fixed: Bool, br: D.Br, -out: Array<U32>, -out0: Array<U32>, +pos: U32, +last: Bool) -> {W.wh_run(stored, fixed, br, out, pos, last) == wo(W.wh_run(stored, fixed, br, out0, pos, last), out) : W.Wz}:
  match stored fixed:
    case True{} k:
      OSTORED(D.br_bitsx(16n, D.br_align(br)), out, out0, pos, last)
    case False{} True{}:
      {==}
    case False{} False{}:
      OHLIT(D.br_bits(5n, br), out, out0, pos, last)

def OTYPE(+ok: Bool, br: D.Br, -out: Array<U32>, -out0: Array<U32>, +pos: U32, +h: U32) -> {W.wh_type(ok, br, out, pos, h) == wo(W.wh_type(ok, br, out0, pos, h), out) : W.Wz}:
  match ok:
    case True{}:
      ORUN(U32.is_eq(U32.shrn(h, 1n), 0), U32.is_eq(U32.shrn(h, 1n), 1), br, out, out0, pos, U32.is_eq(U32.and(h, 1), 1))
    case False{}:
      {==}

def OHEAD(r: D.Br & U32, -out: Array<U32>, -out0: Array<U32>, +pos: U32) -> {W.wh_head(r, out, pos) == wo(W.wh_head(r, out0, pos), out) : W.Wz}:
  match r:
    case (br, hd):
      +h = hd
      OTYPE(U32.is_lt(h, 6), br, out, out0, pos, h)

# Exported: a header slice on any output window
def OSLH(br: D.Br, -out: Array<U32>, -out0: Array<U32>, +pos: U32) -> {W.sl_head(True{}, br, out, pos) == wo(W.sl_head(True{}, br, out0, pos), out) : W.Wz}:
  OHEAD(D.br_bits(3n, br), out, out0, pos)

# Header lemmas for any view end
# ------------------------------
# wslice's WFX with E < Bd(dE)
def WFXg(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(dE)) == True{} : Bool}, +r: Hb.RS, +hi: {Hb.rinv(r) == True{} : Bool}, +fin: Bool, +R: List<&2, Bool>, +hR: {Nat.is_lt(S.blen(R), 128n) == False{} : Bool}, +hv: {Hb.rview(rs, E, r) == S.app(S.bitsn(3n, Hb.hfx(fin)), R) : List<&2, Bool>}, -out: Array<U32>, +pos: U32) -> {W.sl_head(True{}, Hb.BR(d, rs, n, r), out, pos) == W.Wz{Hb.BR(d, rs, n, Hb.rk(rs, 3n, 3n, r)), out, pos, W.PHuf{D.fixed_rich()}, fin} : W.Wz}:
  +X = Hb.hfx(fin)
  +bte = Hb.BT.eqg(d, hd, dE, hdE, rs, hl, n, hn, E, hEd, r, hi, 3n, {==}, X, Hb.hfx.lt(fin), R, hR, hv)
  +e1 = Equal.cong(D.Br & U32, W.Wz, y => W.wh_head(y, out, pos), D.br_bits(3n, Hb.BR(d, rs, n, r)), (Hb.BR(d, rs, n, Hb.rk(rs, 3n, 3n, r)), X), bte)
  +e2 = Equal.cong(Bool, W.Wz, b => W.wh_run(b, U32.is_eq(U32.shrn(X, 1n), 1), Hb.BR(d, rs, n, Hb.rk(rs, 3n, 3n, r)), out, pos, U32.is_eq(U32.and(X, 1), 1)), U32.is_eq(U32.shrn(X, 1n), 0), False{}, Hb.hfx.f0(fin))
  +e3 = Equal.cong(Bool, W.Wz, b => W.wh_run(False{}, b, Hb.BR(d, rs, n, Hb.rk(rs, 3n, 3n, r)), out, pos, U32.is_eq(U32.and(X, 1), 1)), U32.is_eq(U32.shrn(X, 1n), 1), True{}, Hb.hfx.f1(fin))
  +e4 = Equal.cong(Bool, W.Wz, b => W.wh_run(False{}, True{}, Hb.BR(d, rs, n, Hb.rk(rs, 3n, 3n, r)), out, pos, b), U32.is_eq(U32.and(X, 1), 1), fin, Hb.hfx.f2(fin))
  +et = Equal.cong(Bool, W.Wz, b => W.wh_type(b, Hb.BR(d, rs, n, Hb.rk(rs, 3n, 3n, r)), out, pos, X), U32.is_lt(X, 6), True{}, Ws.hty.fx(fin))
  Equal.trans(W.Wz, W.sl_head(True{}, Hb.BR(d, rs, n, r), out, pos), W.wh_head((Hb.BR(d, rs, n, Hb.rk(rs, 3n, 3n, r)), X), out, pos), W.Wz{Hb.BR(d, rs, n, Hb.rk(rs, 3n, 3n, r)), out, pos, W.PHuf{D.fixed_rich()}, fin}, e1,
   Equal.trans(W.Wz, W.wh_type(U32.is_lt(X, 6), Hb.BR(d, rs, n, Hb.rk(rs, 3n, 3n, r)), out, pos, X), W.wh_type(True{}, Hb.BR(d, rs, n, Hb.rk(rs, 3n, 3n, r)), out, pos, X), W.Wz{Hb.BR(d, rs, n, Hb.rk(rs, 3n, 3n, r)), out, pos, W.PHuf{D.fixed_rich()}, fin}, et,
    Equal.trans(W.Wz, W.wh_run(U32.is_eq(U32.shrn(X, 1n), 0), U32.is_eq(U32.shrn(X, 1n), 1), Hb.BR(d, rs, n, Hb.rk(rs, 3n, 3n, r)), out, pos, U32.is_eq(U32.and(X, 1), 1)), W.wh_run(False{}, U32.is_eq(U32.shrn(X, 1n), 1), Hb.BR(d, rs, n, Hb.rk(rs, 3n, 3n, r)), out, pos, U32.is_eq(U32.and(X, 1), 1)), W.Wz{Hb.BR(d, rs, n, Hb.rk(rs, 3n, 3n, r)), out, pos, W.PHuf{D.fixed_rich()}, fin}, e2,
      Equal.trans(W.Wz, W.wh_run(False{}, U32.is_eq(U32.shrn(X, 1n), 1), Hb.BR(d, rs, n, Hb.rk(rs, 3n, 3n, r)), out, pos, U32.is_eq(U32.and(X, 1), 1)), W.wh_run(False{}, True{}, Hb.BR(d, rs, n, Hb.rk(rs, 3n, 3n, r)), out, pos, U32.is_eq(U32.and(X, 1), 1)), W.Wz{Hb.BR(d, rs, n, Hb.rk(rs, 3n, 3n, r)), out, pos, W.PHuf{D.fixed_rich()}, fin}, e3, e4))))

# sh1's SST.p with E < Bd(dE): the stored header's reader position is its
# Nat position
def SSTpg(+dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +rs: List<&2, U32>, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(dE)) == True{} : Bool}, +r: Hb.RS, +hi: {Hb.rinv(r) == True{} : Bool}, +hR: {Nat.is_lt(S.blen(Hb.rview(rs, E, r)), 128n) == False{} : Bool}) -> {U32.to_nat(Rd.mpos(So.o2(rs, Hb.rpos(r), Hb.rbuf(r), Hb.rcnt(r), Hb.rP(r), Hb.rC(r)))) == Rd.mP(So.o2(rs, Hb.rpos(r), Hb.rbuf(r), Hb.rcnt(r), Hb.rP(r), Hb.rC(r))) : Nat}:
  +h8 = Sh1.SST.b(dE, rs, E, hEd, r, hi, hR)
  +hE1 = Nt.le.lt(Nat.add(4n, Hb.rP(r)), Nat.add(8n, Hb.rP(r)), 1n+E, Rd.add.lt0(Hb.rP(r), 4n), h8)
  +hb1 = Nt.le.lt(Nat.add(4n, Hb.rP(r)), E, Lk.Bd(dE), hE1, hEd)
  +hE2 = Nt.le.lt(Nat.add(4n, Rd.mP(So.o1(rs, Hb.rpos(r), Hb.rbuf(r), Hb.rcnt(r), Hb.rP(r), Hb.rC(r)))), Nat.add(8n, Hb.rP(r)), 1n+E, Sh1.SST.a(rs, r), h8)
  +hb2 = Nt.le.lt(Nat.add(4n, Rd.mP(So.o1(rs, Hb.rpos(r), Hb.rbuf(r), Hb.rcnt(r), Hb.rP(r), Hb.rC(r)))), E, Lk.Bd(dE), hE2, hEd)
  Wh.SO2P(dE, hdE, rs, Hb.rpos(r), Hb.rbuf(r), Hb.rcnt(r), Hb.rP(r), Hb.rC(r), Hb.ri.P(r, hi), Hb.ri.C(r, hi), Hb.ri.c33(r, hi), hb1, hb2)

# The header slice
# ----------------
# the reader after a block's three bits: its view is the rest R
def R3(+rs: List<&2, U32>, +E: Nat, +r: Hb.RS, +hi: {Hb.rinv(r) == True{} : Bool}, +X: U32, +R: List<&2, Bool>, +hR: {Nat.is_lt(S.blen(R), 128n) == False{} : Bool}, +hv: {Hb.rview(rs, E, r) == S.app(S.bitsn(3n, X), R) : List<&2, Bool>}) -> {S.blen(Hb.rview(rs, E, Hb.rk(rs, 3n, 3n, r))) == S.blen(R) : Nat}:
  +h128 : {Nat.is_lt(S.blen(Hb.rview(rs, E, r)), 128n) == False{} : Bool} = V6.GE.tr(S.blen(Hb.rview(rs, E, r)), 131n, 128n, Equal.trans(Bool, Nat.is_lt(S.blen(Hb.rview(rs, E, r)), 131n), Nat.is_lt(Nat.add(3n, S.blen(R)), 131n), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 131n), S.blen(Hb.rview(rs, E, r)), Nat.add(3n, S.blen(R)), KL(Hb.rview(rs, E, r), 3n, X, R, hv)), hR), {==})
  +Y = U32.and(Rd.mbuf(Rd.mloop(4n, rs, 3n, Hb.rpos(r), Hb.rbuf(r), Hb.rcnt(r), Hb.rP(r), Hb.rC(r))), Rd.mask(3n))
  +e1 : {S.blen(Hb.rview(rs, E, r)) == Nat.add(3n, S.blen(Hb.rview(rs, E, Hb.rk(rs, 3n, 3n, r)))) : Nat} = KL(Hb.rview(rs, E, r), 3n, Y, Hb.rview(rs, E, Hb.rk(rs, 3n, 3n, r)), V6.BTA.v(rs, E, r, hi, 3n, {==}, h128))
  +e2 : {S.blen(Hb.rview(rs, E, r)) == Nat.add(3n, S.blen(R)) : Nat} = KL(Hb.rview(rs, E, r), 3n, X, R, hv)
  Equal.trans(Nat, S.blen(Hb.rview(rs, E, Hb.rk(rs, 3n, 3n, r))), pr(pr(pr(S.blen(Hb.rview(rs, E, r))))), S.blen(R), Equal.cong(Nat, Nat, z => pr(pr(pr(z))), Nat.add(3n, S.blen(Hb.rview(rs, E, Hb.rk(rs, 3n, 3n, r)))), S.blen(Hb.rview(rs, E, r)), Equal.sym(Nat, S.blen(Hb.rview(rs, E, r)), Nat.add(3n, S.blen(Hb.rview(rs, E, Hb.rk(rs, 3n, 3n, r)))), e1)), Equal.cong(Nat, Nat, z => pr(pr(pr(z))), S.blen(Hb.rview(rs, E, r)), Nat.add(3n, S.blen(R)), e2))

# the reader after a block's three bits X, then R (R >= 128 bits): an
# invariant reader whose view is R, no longer than r's
def R3i(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(dE)) == True{} : Bool}, +r: Hb.RS, +hi: {Hb.rinv(r) == True{} : Bool}, +X: U32, +R: List<&2, Bool>, +hR: {Nat.is_lt(S.blen(R), 128n) == False{} : Bool}, +hv: {Hb.rview(rs, E, r) == S.app(S.bitsn(3n, X), R) : List<&2, Bool>}) -> {Hb.rinv(Hb.rk(rs, 3n, 3n, r)) == True{} : Bool}:
  Sh1.SHB.ig(d, hd, dE, hdE, rs, hl, n, hn, E, hEd, r, hi, Equal.trans(Bool, Nat.is_lt(S.blen(Hb.rview(rs, E, r)), 131n), Nat.is_lt(Nat.add(3n, S.blen(R)), 131n), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 131n), S.blen(Hb.rview(rs, E, r)), Nat.add(3n, S.blen(R)), KL(Hb.rview(rs, E, r), 3n, X, R, hv)), hR))

def R3le(+rs: List<&2, U32>, +E: Nat, +r: Hb.RS, +hi: {Hb.rinv(r) == True{} : Bool}, +X: U32, +R: List<&2, Bool>, +hR: {Nat.is_lt(S.blen(R), 128n) == False{} : Bool}, +hv: {Hb.rview(rs, E, r) == S.app(S.bitsn(3n, X), R) : List<&2, Bool>}) -> {Nat.is_lt(S.blen(Hb.rview(rs, E, Hb.rk(rs, 3n, 3n, r))), 1n+S.blen(Hb.rview(rs, E, r))) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(S.blen(Hb.rview(rs, E, Hb.rk(rs, 3n, 3n, r))), 1n+S.blen(Hb.rview(rs, E, r))), Nat.is_lt(S.blen(R), 1n+S.blen(Hb.rview(rs, E, r))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+S.blen(Hb.rview(rs, E, r))), S.blen(Hb.rview(rs, E, Hb.rk(rs, 3n, 3n, r))), S.blen(R), R3(rs, E, r, hi, X, R, hR, hv)), SUFE(Hb.rview(rs, E, r), S.bitsn(3n, X), R, hv))

def R3ge(+rs: List<&2, U32>, +E: Nat, +r: Hb.RS, +hi: {Hb.rinv(r) == True{} : Bool}, +X: U32, +R: List<&2, Bool>, +hR: {Nat.is_lt(S.blen(R), 128n) == False{} : Bool}, +hv: {Hb.rview(rs, E, r) == S.app(S.bitsn(3n, X), R) : List<&2, Bool>}) -> {Nat.is_lt(S.blen(Hb.rview(rs, E, Hb.rk(rs, 3n, 3n, r))), 128n) == False{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(S.blen(Hb.rview(rs, E, Hb.rk(rs, 3n, 3n, r))), 128n), Nat.is_lt(S.blen(R), 128n), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 128n), S.blen(Hb.rview(rs, E, Hb.rk(rs, 3n, 3n, r))), S.blen(R), R3(rs, E, r, hi, X, R, hR, hv)), hR)

# a stored header's end: before a header (LEN 0) or in the stored block
def FGO(+em: Bool, +d: Nat, +rs: List<&2, U32>, +n: U32, +E: Nat, +Q: Nat, +L0: Nat, +r4: Hb.RS, +hi4: {Hb.rinv(r4) == True{} : Bool}, +hle: {Nat.is_lt(S.blen(Hb.rview(rs, E, r4)), 1n+L0) == True{} : Bool}, +h33: {Nat.is_lt(S.blen(Hb.rview(rs, E, r4)), 33n) == False{} : Bool}, out: Array<U32>, +pos: U32, +len: U32, +fin: Bool) -> SR<d, rs, n, E, Q, L0, W.wh_go(em, Hb.BR(d, rs, n, r4), out, pos, len, fin)>:
  match em:
    case True{}:
      SHd{r4, out, pos, fin, hi4, hle, h33, {==}}
    case False{}:
      SSt{r4, out, pos, fin, hi4, hle, h33, len, {==}}

# a stored header's LEN / NLEN check (sh1's SD)
def FSD(+d: Nat, +rs: List<&2, U32>, +n: U32, +E: Nat, +Q: Nat, +L0: Nat, +Lv: U32, +nl: U32, -br4: D.Br, out: Array<U32>, +pos: U32, +fin: Bool, -x: W.Wz, +r4: Hb.RS, +hi4: {Hb.rinv(r4) == True{} : Bool}, +hle: {Nat.is_lt(S.blen(Hb.rview(rs, E, r4)), 1n+L0) == True{} : Bool}, +h33: {Nat.is_lt(S.blen(Hb.rview(rs, E, r4)), 33n) == False{} : Bool}, +hb: {br4 == Hb.BR(d, rs, n, r4) : D.Br}, s: Sh1.SD<Lv, nl, br4, out, pos, fin, x>) -> SR<d, rs, n, E, Q, L0, x>:
  match s:
    case Sh1.SBad{+hN, +he}:
      SDead{br4, out, pos, he}
    case Sh1.SOk{+hN, +he}:
      SR.tr(d, rs, n, E, Q, L0, x, W.wh_go(U32.is_eq(Lv, 0), Hb.BR(d, rs, n, r4), out, pos, Lv, fin), Equal.trans(W.Wz, x, W.wh_go(U32.is_eq(Lv, 0), br4, out, pos, Lv, fin), W.wh_go(U32.is_eq(Lv, 0), Hb.BR(d, rs, n, r4), out, pos, Lv, fin), he, Equal.cong(D.Br, W.Wz, b => W.wh_go(U32.is_eq(Lv, 0), b, out, pos, Lv, fin), br4, Hb.BR(d, rs, n, r4), hb)), FGO(U32.is_eq(Lv, 0), d, rs, n, E, Q, L0, r4, hi4, hle, h33, out, pos, Lv, fin))

# a stored block's header after its three bits (sh1's SSTg)
def FST(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(dE)) == True{} : Bool}, +Q: Nat, +L0: Nat, +r: Hb.RS, +hi: {Hb.rinv(r) == True{} : Bool}, +hR: {Nat.is_lt(S.blen(Hb.rview(rs, E, r)), 128n) == False{} : Bool}, +hle: {Nat.is_lt(S.blen(Hb.rview(rs, E, r)), 1n+L0) == True{} : Bool}, out: Array<U32>, +pos: U32, +fin: Bool) -> SR<d, rs, n, E, Q, L0, W.wh_stored(D.br_bitsx(16n, D.br_align(Hb.BR(d, rs, n, r))), out, pos, fin)>:
  +o2 = So.o2(rs, Hb.rpos(r), Hb.rbuf(r), Hb.rcnt(r), Hb.rP(r), Hb.rC(r))
  +Lv = So.slen(rs, Hb.rpos(r), Hb.rbuf(r), Hb.rcnt(r), Hb.rP(r), Hb.rC(r))
  +nl = U32.and(Rd.mbuf(o2), Rd.mask(16n))
  +B = S.bbits(So.seg2(rs, E, Rd.mP(o2)))
  +pad = U32.to_nat(U32.mod(Hb.rcnt(r), 8))
  +r4 : Hb.RS = Hb.RS{Rd.mpos(o2), 0, 0, Rd.mP(o2), 0n}
  +ev : {Hb.rview(rs, E, r) == S.app(S.bitsn(pad, Hb.rbuf(r)), S.app(S.bitsn(16n, Lv), S.app(S.bitsn(16n, nl), B))) : List<&2, Bool>} = Sh1.SST.v(rs, E, r, hi, hR)
  +hi4 : {Hb.rinv(r4) == True{} : Bool} = Hb.ri.mk(r4, SSTpg(dE, hdE, rs, E, hEd, r, hi, hR), {==}, {==}, {==})
  +a1 = SUFE(Hb.rview(rs, E, r), S.bitsn(pad, Hb.rbuf(r)), S.app(S.bitsn(16n, Lv), S.app(S.bitsn(16n, nl), B)), ev)
  +a2 = SUF(S.bitsn(16n, Lv), S.app(S.bitsn(16n, nl), B))
  +a3 = SUF(S.bitsn(16n, nl), B)
  +hl4 : {Nat.is_lt(S.blen(B), 1n+L0) == True{} : Bool} = LE3(S.blen(B), S.blen(S.app(S.bitsn(16n, nl), B)), L0, a3, LE3(S.blen(S.app(S.bitsn(16n, nl), B)), S.blen(S.app(S.bitsn(16n, Lv), S.app(S.bitsn(16n, nl), B))), L0, a2, LE3(S.blen(S.app(S.bitsn(16n, Lv), S.app(S.bitsn(16n, nl), B))), S.blen(Hb.rview(rs, E, r)), L0, a1, hle)))
  +e1 : {S.blen(Hb.rview(rs, E, r)) == Nat.add(pad, S.blen(S.app(S.bitsn(16n, Lv), S.app(S.bitsn(16n, nl), B)))) : Nat} = KL(Hb.rview(rs, E, r), pad, Hb.rbuf(r), S.app(S.bitsn(16n, Lv), S.app(S.bitsn(16n, nl), B)), ev)
  +e2 : {S.blen(S.app(S.bitsn(16n, Lv), S.app(S.bitsn(16n, nl), B))) == Nat.add(16n, S.blen(S.app(S.bitsn(16n, nl), B))) : Nat} = KL(S.app(S.bitsn(16n, Lv), S.app(S.bitsn(16n, nl), B)), 16n, Lv, S.app(S.bitsn(16n, nl), B), {==})
  +e3 : {S.blen(S.app(S.bitsn(16n, nl), B)) == Nat.add(16n, S.blen(B)) : Nat} = KL(S.app(S.bitsn(16n, nl), B), 16n, nl, B, {==})
  +e4 : {S.blen(Hb.rview(rs, E, r)) == Nat.add(pad, Nat.add(16n, Nat.add(16n, S.blen(B)))) : Nat} = Equal.trans(Nat, S.blen(Hb.rview(rs, E, r)), Nat.add(pad, S.blen(S.app(S.bitsn(16n, Lv), S.app(S.bitsn(16n, nl), B)))), Nat.add(pad, Nat.add(16n, Nat.add(16n, S.blen(B)))), e1, Equal.cong(Nat, Nat, z => Nat.add(pad, z), S.blen(S.app(S.bitsn(16n, Lv), S.app(S.bitsn(16n, nl), B))), Nat.add(16n, Nat.add(16n, S.blen(B))), Equal.trans(Nat, S.blen(S.app(S.bitsn(16n, Lv), S.app(S.bitsn(16n, nl), B))), Nat.add(16n, S.blen(S.app(S.bitsn(16n, nl), B))), Nat.add(16n, Nat.add(16n, S.blen(B))), e2, Equal.cong(Nat, Nat, z => Nat.add(16n, z), S.blen(S.app(S.bitsn(16n, nl), B)), Nat.add(16n, S.blen(B)), e3))))
  +h128 : {Nat.is_lt(Nat.add(pad, Nat.add(16n, Nat.add(16n, S.blen(B)))), 128n) == False{} : Bool} = Equal.trans(Bool, Nat.is_lt(Nat.add(pad, Nat.add(16n, Nat.add(16n, S.blen(B)))), 128n), Nat.is_lt(S.blen(Hb.rview(rs, E, r)), 128n), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 128n), Nat.add(pad, Nat.add(16n, Nat.add(16n, S.blen(B)))), S.blen(Hb.rview(rs, E, r)), Equal.sym(Nat, S.blen(Hb.rview(rs, E, r)), Nat.add(pad, Nat.add(16n, Nat.add(16n, S.blen(B)))), e4)), hR)
  +h334 : {Nat.is_lt(S.blen(B), 33n) == False{} : Bool} = G33(pad, S.blen(B), PAD8(Hb.rcnt(r)), h128)
  FSD(d, rs, n, E, Q, L0, Lv, nl, Hb.BR(d, rs, n, r4), out, pos, fin, W.wh_stored(D.br_bitsx(16n, D.br_align(Hb.BR(d, rs, n, r))), out, pos, fin), r4, hi4, hl4, h334, {==}, Sh1.SSTg(d, hd, dE, hdE, rs, hl, n, hn, E, hEd, r, hi, hR, out, pos, fin))

# a fixed block's header: its tables (hblock's FTR, FT1, FT2)
def FFX(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(dE)) == True{} : Bool}, +r: Hb.RS, +hi: {Hb.rinv(r) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +fin: Bool, +R: List<&2, Bool>, +hR: {Nat.is_lt(S.blen(R), 128n) == False{} : Bool}, +hv: {Hb.rview(rs, E, r) == S.app(S.bitsn(3n, Hb.hfx(fin)), R) : List<&2, Bool>}, out: Array<U32>, +pos: U32) -> SR<d, rs, n, E, Q, S.blen(Hb.rview(rs, E, r)), W.sl_head(True{}, Hb.BR(d, rs, n, r), out, pos)>:
  +e = Equal.trans(W.Wz, W.sl_head(True{}, Hb.BR(d, rs, n, r), out, pos), W.Wz{Hb.BR(d, rs, n, Hb.rk(rs, 3n, 3n, r)), out, pos, W.PHuf{D.fixed_rich()}, fin}, W.Wz{Hb.BR(d, rs, n, Hb.rk(rs, 3n, 3n, r)), out, pos, W.PHuf{D.Hs{Hb.RHF(Hf.FLT(), St.fixlit(), 288, False{}), Hb.RHF(Hf.FDT(), St.fixdst(), 30, True{})}}, fin}, WFXg(d, hd, dE, hdE, rs, hl, n, hn, E, hEd, r, hi, fin, R, hR, hv, out, pos), Equal.cong(D.Hs, W.Wz, h => W.Wz{Hb.BR(d, rs, n, Hb.rk(rs, 3n, 3n, r)), out, pos, W.PHuf{h}, fin}, D.fixed_rich(), D.Hs{Hb.RHF(Hf.FLT(), St.fixlit(), 288, False{}), Hb.RHF(Hf.FDT(), St.fixdst(), 30, True{})}, Hb.FTR()))
  SHf{Hb.rk(rs, 3n, 3n, r), out, pos, fin, R3i(d, hd, dE, hdE, rs, hl, n, hn, E, hEd, r, hi, Hb.hfx(fin), R, hR, hv), R3le(rs, E, r, hi, Hb.hfx(fin), R, hR, hv), V6.GE.tr(S.blen(Hb.rview(rs, E, Hb.rk(rs, 3n, 3n, r))), 128n, 33n, R3ge(rs, E, r, hi, Hb.hfx(fin), R, hR, hv), {==}), 9n, Hf.FLT(), St.fixlit(), 288, Hb.FT1(Q, hQ, St.fixlit(), {==}), 5n, Hf.FDT(), St.fixdst(), 30, Hb.FT2(Q, hQ, St.fixdst(), {==}), e}

# a stored block's header (sh1's SSTg after the three bits)
def FSB(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(dE)) == True{} : Bool}, +r: Hb.RS, +hi: {Hb.rinv(r) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +fin: Bool, +R: List<&2, Bool>, +hR: {Nat.is_lt(S.blen(R), 128n) == False{} : Bool}, +hv: {Hb.rview(rs, E, r) == S.app(S.bitsn(3n, D.b2u(fin)), R) : List<&2, Bool>}, out: Array<U32>, +pos: U32) -> SR<d, rs, n, E, Q, S.blen(Hb.rview(rs, E, r)), W.wh_stored(D.br_bitsx(16n, D.br_align(Hb.BR(d, rs, n, Hb.rk(rs, 3n, 3n, r)))), out, pos, fin)>:
  FST(d, hd, dE, hdE, rs, hl, n, hn, E, hEd, Q, S.blen(Hb.rview(rs, E, r)), Hb.rk(rs, 3n, 3n, r), R3i(d, hd, dE, hdE, rs, hl, n, hn, E, hEd, r, hi, D.b2u(fin), R, hR, hv), R3ge(rs, E, r, hi, D.b2u(fin), R, hR, hv), R3le(rs, E, r, hi, D.b2u(fin), R, hR, hv), out, pos, fin)

# a dynamic block's header (wdyn's WDHg, on a window put back by OSLH)
def FDY(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(dE)) == True{} : Bool}, +r: Hb.RS, +hi: {Hb.rinv(r) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +fin: Bool, +nl: Nat, +nd: Nat, +nc: Nat, +cl: List<&2, Nat>, +rle: List<&2, St.Rt>, +lit: List<&2, Nat>, +dst: List<&2, Nat>, +rest: List<&2, Bool>, +hR: {Nat.is_lt(S.blen(rest), 128n) == False{} : Bool}, +hv: {Hb.rview(rs, E, r) == S.app([fin, False{}, True{}], S.app(S.bitsn(5n, U32.from_nat(Nat.sub(nl, 257n))), S.app(S.bitsn(5n, U32.from_nat(Nat.sub(nd, 1n))), S.app(S.bitsn(4n, U32.from_nat(Nat.sub(nc, 4n))), S.app(St.enccl(nc, 0n, cl), S.app(St.encr(cl, rle), rest)))))) : List<&2, Bool>}, +hwd: {Hd.dbw(nl, nd, nc, cl, rle, lit, dst, Q) == True{} : Bool}, +h287: {Nat.is_lt(nl, 287n) == True{} : Bool}, +hr16: {St.r16(rle) == True{} : Bool}, out: Array<U32>, +pos: U32) -> SR<d, rs, n, E, Q, S.blen(Hb.rview(rs, E, r)), W.sl_head(True{}, Hb.BR(d, rs, n, r), out, pos)>:
  +e = Equal.trans(W.Wz, W.sl_head(True{}, Hb.BR(d, rs, n, r), out, pos), wo(W.sl_head(True{}, Hb.BR(d, rs, n, r), Arr.AR.toArr(Pk.packr(0n, [])), pos), out), W.Wz{Hb.BR(d, rs, n, Hd.rlR(Hd.ann(rle), rs, cl, Hd.clr(nc, rs, Hb.rk(rs, 4n, 4n, Hb.rk(rs, 5n, 5n, Hb.rk(rs, 5n, 5n, Hb.rk(rs, 3n, 3n, r))))))), out, pos, W.PHuf{D.Hs{Hb.RHF(Hh.Tr(9n, Hd.rlS(Hd.ann(rle), [], 0)), lit, (U32.from_nat(Nat.sub(nl, 257n)) + 257 : U32), False{}), Hb.RHF(Hh.Tr(5n, Hh.spf(U32.to_nat((U32.from_nat(Nat.sub(nd, 1n)) + 1 : U32)), 9n, Hh.Tr(9n, Hd.rlS(Hd.ann(rle), [], 0)), [], U32.to_nat((U32.from_nat(Nat.sub(nl, 257n)) + 257 : U32)))), dst, (U32.from_nat(Nat.sub(nd, 1n)) + 1 : U32), True{})}}, fin}, OSLH(Hb.BR(d, rs, n, r), out, Arr.AR.toArr(Pk.packr(0n, [])), pos), Equal.cong(W.Wz, W.Wz, z => wo(z, out), W.sl_head(True{}, Hb.BR(d, rs, n, r), Arr.AR.toArr(Pk.packr(0n, [])), pos), W.Wz{Hb.BR(d, rs, n, Hd.rlR(Hd.ann(rle), rs, cl, Hd.clr(nc, rs, Hb.rk(rs, 4n, 4n, Hb.rk(rs, 5n, 5n, Hb.rk(rs, 5n, 5n, Hb.rk(rs, 3n, 3n, r))))))), Arr.AR.toArr(Pk.packr(0n, [])), pos, W.PHuf{D.Hs{Hb.RHF(Hh.Tr(9n, Hd.rlS(Hd.ann(rle), [], 0)), lit, (U32.from_nat(Nat.sub(nl, 257n)) + 257 : U32), False{}), Hb.RHF(Hh.Tr(5n, Hh.spf(U32.to_nat((U32.from_nat(Nat.sub(nd, 1n)) + 1 : U32)), 9n, Hh.Tr(9n, Hd.rlS(Hd.ann(rle), [], 0)), [], U32.to_nat((U32.from_nat(Nat.sub(nl, 257n)) + 257 : U32)))), dst, (U32.from_nat(Nat.sub(nd, 1n)) + 1 : U32), True{})}}, fin}, Wdy.WDHg(d, hd, dE, hdE, rs, hl, n, hn, E, hEd, r, hi, 0n, [], pos, Q, hQ, fin, nl, nd, nc, cl, rle, lit, dst, rest, hR, hv, hwd, h287, hr16)))
  +ev : {Hb.rview(rs, E, Hd.rlR(Hd.ann(rle), rs, cl, Hd.clr(nc, rs, Hb.rk(rs, 4n, 4n, Hb.rk(rs, 5n, 5n, Hb.rk(rs, 5n, 5n, Hb.rk(rs, 3n, 3n, r))))))) == rest : List<&2, Bool>} = Wdy.WDH.vg(d, hd, dE, hdE, rs, hl, n, hn, E, hEd, r, hi, Q, hQ, fin, nl, nd, nc, cl, rle, lit, dst, rest, hR, hv, hwd)
  +c6 = SUF(St.encr(cl, rle), rest)
  +c5 = SUF(St.enccl(nc, 0n, cl), S.app(St.encr(cl, rle), rest))
  +c4 = SUF(S.bitsn(4n, U32.from_nat(Nat.sub(nc, 4n))), S.app(St.enccl(nc, 0n, cl), S.app(St.encr(cl, rle), rest)))
  +c3 = SUF(S.bitsn(5n, U32.from_nat(Nat.sub(nd, 1n))), S.app(S.bitsn(4n, U32.from_nat(Nat.sub(nc, 4n))), S.app(St.enccl(nc, 0n, cl), S.app(St.encr(cl, rle), rest))))
  +c2 = SUF(S.bitsn(5n, U32.from_nat(Nat.sub(nl, 257n))), S.app(S.bitsn(5n, U32.from_nat(Nat.sub(nd, 1n))), S.app(S.bitsn(4n, U32.from_nat(Nat.sub(nc, 4n))), S.app(St.enccl(nc, 0n, cl), S.app(St.encr(cl, rle), rest)))))
  +c1 = SUFE(Hb.rview(rs, E, r), [fin, False{}, True{}], S.app(S.bitsn(5n, U32.from_nat(Nat.sub(nl, 257n))), S.app(S.bitsn(5n, U32.from_nat(Nat.sub(nd, 1n))), S.app(S.bitsn(4n, U32.from_nat(Nat.sub(nc, 4n))), S.app(St.enccl(nc, 0n, cl), S.app(St.encr(cl, rle), rest))))), hv)
  +hr : {Nat.is_lt(S.blen(rest), 1n+S.blen(Hb.rview(rs, E, r))) == True{} : Bool} = LE3(S.blen(rest), S.blen(S.app(St.encr(cl, rle), rest)), S.blen(Hb.rview(rs, E, r)), c6, LE3(S.blen(S.app(St.encr(cl, rle), rest)), S.blen(S.app(St.enccl(nc, 0n, cl), S.app(St.encr(cl, rle), rest))), S.blen(Hb.rview(rs, E, r)), c5, LE3(S.blen(S.app(St.enccl(nc, 0n, cl), S.app(St.encr(cl, rle), rest))), S.blen(S.app(S.bitsn(4n, U32.from_nat(Nat.sub(nc, 4n))), S.app(St.enccl(nc, 0n, cl), S.app(St.encr(cl, rle), rest)))), S.blen(Hb.rview(rs, E, r)), c4, LE3(S.blen(S.app(S.bitsn(4n, U32.from_nat(Nat.sub(nc, 4n))), S.app(St.enccl(nc, 0n, cl), S.app(St.encr(cl, rle), rest)))), S.blen(S.app(S.bitsn(5n, U32.from_nat(Nat.sub(nd, 1n))), S.app(S.bitsn(4n, U32.from_nat(Nat.sub(nc, 4n))), S.app(St.enccl(nc, 0n, cl), S.app(St.encr(cl, rle), rest))))), S.blen(Hb.rview(rs, E, r)), c3, LE3(S.blen(S.app(S.bitsn(5n, U32.from_nat(Nat.sub(nd, 1n))), S.app(S.bitsn(4n, U32.from_nat(Nat.sub(nc, 4n))), S.app(St.enccl(nc, 0n, cl), S.app(St.encr(cl, rle), rest))))), S.blen(S.app(S.bitsn(5n, U32.from_nat(Nat.sub(nl, 257n))), S.app(S.bitsn(5n, U32.from_nat(Nat.sub(nd, 1n))), S.app(S.bitsn(4n, U32.from_nat(Nat.sub(nc, 4n))), S.app(St.enccl(nc, 0n, cl), S.app(St.encr(cl, rle), rest)))))), S.blen(Hb.rview(rs, E, r)), c2, c1)))))
  +el : {S.blen(Hb.rview(rs, E, Hd.rlR(Hd.ann(rle), rs, cl, Hd.clr(nc, rs, Hb.rk(rs, 4n, 4n, Hb.rk(rs, 5n, 5n, Hb.rk(rs, 5n, 5n, Hb.rk(rs, 3n, 3n, r)))))))) == S.blen(rest) : Nat} = Equal.cong(List<&2, Bool>, Nat, z => S.blen(z), Hb.rview(rs, E, Hd.rlR(Hd.ann(rle), rs, cl, Hd.clr(nc, rs, Hb.rk(rs, 4n, 4n, Hb.rk(rs, 5n, 5n, Hb.rk(rs, 5n, 5n, Hb.rk(rs, 3n, 3n, r))))))), rest, ev)
  +hle : {Nat.is_lt(S.blen(Hb.rview(rs, E, Hd.rlR(Hd.ann(rle), rs, cl, Hd.clr(nc, rs, Hb.rk(rs, 4n, 4n, Hb.rk(rs, 5n, 5n, Hb.rk(rs, 5n, 5n, Hb.rk(rs, 3n, 3n, r)))))))), 1n+S.blen(Hb.rview(rs, E, r))) == True{} : Bool} = Equal.trans(Bool, Nat.is_lt(S.blen(Hb.rview(rs, E, Hd.rlR(Hd.ann(rle), rs, cl, Hd.clr(nc, rs, Hb.rk(rs, 4n, 4n, Hb.rk(rs, 5n, 5n, Hb.rk(rs, 5n, 5n, Hb.rk(rs, 3n, 3n, r)))))))), 1n+S.blen(Hb.rview(rs, E, r))), Nat.is_lt(S.blen(rest), 1n+S.blen(Hb.rview(rs, E, r))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+S.blen(Hb.rview(rs, E, r))), S.blen(Hb.rview(rs, E, Hd.rlR(Hd.ann(rle), rs, cl, Hd.clr(nc, rs, Hb.rk(rs, 4n, 4n, Hb.rk(rs, 5n, 5n, Hb.rk(rs, 5n, 5n, Hb.rk(rs, 3n, 3n, r)))))))), S.blen(rest), el), hr)
  +h33 : {Nat.is_lt(S.blen(Hb.rview(rs, E, Hd.rlR(Hd.ann(rle), rs, cl, Hd.clr(nc, rs, Hb.rk(rs, 4n, 4n, Hb.rk(rs, 5n, 5n, Hb.rk(rs, 5n, 5n, Hb.rk(rs, 3n, 3n, r)))))))), 33n) == False{} : Bool} = Equal.trans(Bool, Nat.is_lt(S.blen(Hb.rview(rs, E, Hd.rlR(Hd.ann(rle), rs, cl, Hd.clr(nc, rs, Hb.rk(rs, 4n, 4n, Hb.rk(rs, 5n, 5n, Hb.rk(rs, 5n, 5n, Hb.rk(rs, 3n, 3n, r)))))))), 33n), Nat.is_lt(S.blen(rest), 33n), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 33n), S.blen(Hb.rview(rs, E, Hd.rlR(Hd.ann(rle), rs, cl, Hd.clr(nc, rs, Hb.rk(rs, 4n, 4n, Hb.rk(rs, 5n, 5n, Hb.rk(rs, 5n, 5n, Hb.rk(rs, 3n, 3n, r)))))))), S.blen(rest), el), V6.GE.tr(S.blen(rest), 128n, 33n, hR, {==}))
  SHf{Hd.rlR(Hd.ann(rle), rs, cl, Hd.clr(nc, rs, Hb.rk(rs, 4n, 4n, Hb.rk(rs, 5n, 5n, Hb.rk(rs, 5n, 5n, Hb.rk(rs, 3n, 3n, r)))))), out, pos, fin, Wdy.WDH.ig(d, hd, dE, hdE, rs, hl, n, hn, E, hEd, r, hi, Q, hQ, fin, nl, nd, nc, cl, rle, lit, dst, rest, hR, hv, hwd), hle, h33, 9n, Hh.Tr(9n, Hd.rlS(Hd.ann(rle), [], 0)), lit, (U32.from_nat(Nat.sub(nl, 257n)) + 257 : U32), Wdy.WDH.tlg(d, hd, dE, hdE, rs, hl, n, hn, E, hEd, r, hi, Q, hQ, fin, nl, nd, nc, cl, rle, lit, dst, rest, hR, hv, hwd), 5n, Hh.Tr(5n, Hh.spf(U32.to_nat((U32.from_nat(Nat.sub(nd, 1n)) + 1 : U32)), 9n, Hh.Tr(9n, Hd.rlS(Hd.ann(rle), [], 0)), [], U32.to_nat((U32.from_nat(Nat.sub(nl, 257n)) + 257 : U32)))), dst, (U32.from_nat(Nat.sub(nd, 1n)) + 1 : U32), Wdy.WDH.tdg(d, hd, dE, hdE, rs, hl, n, hn, E, hEd, r, hi, Q, hQ, fin, nl, nd, nc, cl, rle, lit, dst, rest, hR, hv, hwd), e}

# sh4's S3T read as a slice result
def FHT(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(dE)) == True{} : Bool}, +r: Hb.RS, +hi: {Hb.rinv(r) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, out: Array<U32>, +pos: U32, t: Sh4.S3T<d, rs, n, E, r, Q, out, pos, W.sl_head(True{}, Hb.BR(d, rs, n, r), out, pos)>) -> SR<d, rs, n, E, Q, S.blen(Hb.rview(rs, E, r)), W.sl_head(True{}, Hb.BR(d, rs, n, r), out, pos)>:
  match t:
    case Sh4.TBad{br, +he}:
      SDead{br, out, pos, he}
    case Sh4.TSto{+fin, +R, +hR, +hv, +he}:
      SR.tr(d, rs, n, E, Q, S.blen(Hb.rview(rs, E, r)), W.sl_head(True{}, Hb.BR(d, rs, n, r), out, pos), W.wh_stored(D.br_bitsx(16n, D.br_align(Hb.BR(d, rs, n, Hb.rk(rs, 3n, 3n, r)))), out, pos, fin), he, FSB(d, hd, dE, hdE, rs, hl, n, hn, E, hEd, r, hi, Q, hQ, fin, R, hR, hv, out, pos))
    case Sh4.TFix{+fin, +R, +hR, +hv}:
      FFX(d, hd, dE, hdE, rs, hl, n, hn, E, hEd, r, hi, Q, hQ, fin, R, hR, hv, out, pos)
    case Sh4.TDyn{+fin, +nl, +nd, +nc, +cl, +rle, +lit, +dst, +rest, +hR, +hv, +hwd, +h287, +hr16}:
      FDY(d, hd, dE, hdE, rs, hl, n, hn, E, hEd, r, hi, Q, hQ, fin, nl, nd, nc, cl, rle, lit, dst, rest, hR, hv, hwd, h287, hr16, out, pos)

# Exported: a header slice from a reader with room for any header (sh4's
# S3Hg): bad, or a phase with a reader no further back and 33 bits on
def FHD(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(dE)) == True{} : Bool}, +r: Hb.RS, +hi: {Hb.rinv(r) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +F: Nat, +hF: {Nat.is_lt(F, 320n) == False{} : Bool}, +hV: {Nat.is_lt(S.blen(Hb.rview(rs, E, r)), Nat.add(3n, Nat.add(71n, Nat.add(7n, Sh3.wm(F))))) == False{} : Bool}, out: Array<U32>, +pos: U32) -> SR<d, rs, n, E, Q, S.blen(Hb.rview(rs, E, r)), W.sl_head(True{}, Hb.BR(d, rs, n, r), out, pos)>:
  FHT(d, hd, dE, hdE, rs, hl, n, hn, E, hEd, r, hi, Q, hQ, out, pos, Sh4.S3Hg(d, hd, dE, hdE, rs, hl, n, hn, E, hEd, r, hi, Q, hQ, F, hF, hV, out, pos))
