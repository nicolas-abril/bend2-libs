# Step 5 of PROOF-PLAN.md's "Streaming": where the windowed decoder
# stands in the stream, as a model. A model place Mp is before a block
# header (MH: the blocks fs left, with their paddings ps, from bit offset
# o), inside a Huffman block (MU: its tokens ts left under the codes l1,
# l2, then its end of block, BFINAL fin, then the blocks after it from
# offset o), or inside a stored block (MS: its bytes bs left, then the
# blocks after it). menc is the bits left from there, msem the bytes the
# stream ends with after a history h, mwf whether the rest is well formed
# after h. The lemmas here are the model's steps: what a slice reads and
# where the model goes.
import Base
import ./spec.bend as S
import ./stream.bend as St
import ./rbits.bend as RB
import ./hblock.bend as Hb
import ./wcodes.bend as Wc
import ./wbud.bend as Wb
import ./decoder.bend as Dc
import ./hdyn.bend as Hy
import ./wassoc.bend as Wa
import ./wout.bend as Wo
import ../../proof-kit/array.bend as Arr

type Mp is Data:
  MH{o: Nat, fs: List<&2, St.Fb>, ps: List<&2, List<&2, Bool>>}
  MU{l1: List<&2, Nat>, l2: List<&2, Nat>, ts: List<&2, St.Tk>, fin: Bool, o: Nat, fs: List<&2, St.Fb>, ps: List<&2, List<&2, Bool>>}
  MS{bs: List<&2, U32>, fin: Bool, o: Nat, fs: List<&2, St.Fb>, ps: List<&2, List<&2, Bool>>}

# the bits left
def menc(+m: Mp) -> List<&2, Bool>:
  match m:
    case MH{+o, +fs, +ps}:
      St.encp(fs, ps, o)
    case MU{+l1, +l2, +ts, +fin, +o, +fs, +ps}:
      S.app(St.encts(l1, l2, ts), St.encp(fs, ps, o))
    case MS{+bs, +fin, +o, +fs, +ps}:
      S.app(S.bbits(bs), St.encp(fs, ps, o))

# the bytes after h, most recent first
def msem(+m: Mp, +h: List<&2, U32>) -> List<&2, U32>:
  match m:
    case MH{+o, +fs, +ps}:
      St.sem(fs, h)
    case MU{+l1, +l2, +ts, +fin, +o, +fs, +ps}:
      St.sem(fs, St.tsem(ts, h))
    case MS{+bs, +fin, +o, +fs, +ps}:
      St.sem(fs, St.onto(bs, h))

# the rest well formed after h: the block's tokens fit h (stored: bytes),
# fin says whether the blocks after are none, those are well formed
def mwf(+m: Mp, +h: List<&2, U32>, +Q: Nat) -> Bool:
  match m:
    case MH{+o, +fs, +ps}:
      Dc.wfg(fs, h, Q)
    case MU{+l1, +l2, +ts, +fin, +o, +fs, +ps}:
      Bool.and(Hb.tsw(ts, l1, l2, h), Bool.and(Dc.beq(fin, Dc.isnilF(fs)), Dc.wfg(fs, St.tsem(ts, h), Q)))
    case MS{+bs, +fin, +o, +fs, +ps}:
      Bool.and(Dc.bok(bs), Bool.and(Dc.beq(fin, Dc.isnilF(fs)), Dc.wfg(fs, St.onto(bs, h), Q)))

# Huffman blocks
# --------------

# Exported: k tokens of a Huffman block read (enctl of the first k), the
# model goes on with the rest of them
def MU.enc(+n: Nat, +l1: List<&2, Nat>, +l2: List<&2, Nat>, +ts: List<&2, St.Tk>, +fin: Bool, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>) -> {menc(MU{l1, l2, ts, fin, o, fs, ps}) == S.app(Wc.enctl(l1, l2, Wb.ttk(n, ts)), menc(MU{l1, l2, Wb.tdp(n, ts), fin, o, fs, ps})) : List<&2, Bool>}:
  +A = Wc.enctl(l1, l2, Wb.ttk(n, ts))
  +B = St.encts(l1, l2, Wb.tdp(n, ts))
  +X = St.encp(fs, ps, o)
  Equal.trans(List<&2, Bool>, S.app(St.encts(l1, l2, ts), X), S.app(S.app(A, B), X), S.app(A, S.app(B, X)),
    Equal.cong(List<&2, Bool>, List<&2, Bool>, x => S.app(x, X), St.encts(l1, l2, ts), S.app(A, B), Wb.encts.sp(n, ts, l1, l2)),
    RB.app.assoc(A, B, X))

def MU.sem(+n: Nat, +l1: List<&2, Nat>, +l2: List<&2, Nat>, +ts: List<&2, St.Tk>, +fin: Bool, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +h: List<&2, U32>) -> {msem(MU{l1, l2, ts, fin, o, fs, ps}, h) == msem(MU{l1, l2, Wb.tdp(n, ts), fin, o, fs, ps}, St.tsem(Wb.ttk(n, ts), h)) : List<&2, U32>}:
  Equal.cong(List<&2, U32>, List<&2, U32>, x => St.sem(fs, x), St.tsem(ts, h), St.tsem(Wb.tdp(n, ts), St.tsem(Wb.ttk(n, ts), h)), Wb.tsem.sp(n, ts, h))

def MU.wf(+n: Nat, +l1: List<&2, Nat>, +l2: List<&2, Nat>, +ts: List<&2, St.Tk>, +fin: Bool, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +h: List<&2, U32>, +Q: Nat, +w: {mwf(MU{l1, l2, ts, fin, o, fs, ps}, h, Q) == True{} : Bool}) -> {mwf(MU{l1, l2, Wb.tdp(n, ts), fin, o, fs, ps}, St.tsem(Wb.ttk(n, ts), h), Q) == True{} : Bool}:
  +B = Dc.beq(fin, Dc.isnilF(fs))
  +w1 = Arr.BP.and.l(Hb.tsw(ts, l1, l2, h), Bool.and(B, Dc.wfg(fs, St.tsem(ts, h), Q)), w)
  +w2 = Arr.BP.and.r(Hb.tsw(ts, l1, l2, h), Bool.and(B, Dc.wfg(fs, St.tsem(ts, h), Q)), w)
  +wb = Arr.BP.and.l(B, Dc.wfg(fs, St.tsem(ts, h), Q), w2)
  +wg = Arr.BP.and.r(B, Dc.wfg(fs, St.tsem(ts, h), Q), w2)
  +H2 = St.tsem(Wb.tdp(n, ts), St.tsem(Wb.ttk(n, ts), h))
  +wg2 = Equal.trans(Bool, Dc.wfg(fs, H2, Q), Dc.wfg(fs, St.tsem(ts, h), Q), True{},
    Equal.cong(List<&2, U32>, Bool, x => Dc.wfg(fs, x, Q), H2, St.tsem(ts, h), Equal.sym(List<&2, U32>, St.tsem(ts, h), H2, Wb.tsem.sp(n, ts, h))), wg)
  Arr.BP.and.mk(Hb.tsw(Wb.tdp(n, ts), l1, l2, St.tsem(Wb.ttk(n, ts), h)), Bool.and(B, Dc.wfg(fs, H2, Q)), Wb.tsw.dp(n, ts, l1, l2, h, w1),
    Arr.BP.and.mk(B, Dc.wfg(fs, H2, Q), wb, wg2))

# Exported: the first k tokens fit h (wcodes' tswl, for a slice)
def MU.wk(+n: Nat, +l1: List<&2, Nat>, +l2: List<&2, Nat>, +ts: List<&2, St.Tk>, +fin: Bool, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +h: List<&2, U32>, +Q: Nat, +w: {mwf(MU{l1, l2, ts, fin, o, fs, ps}, h, Q) == True{} : Bool}) -> {Wc.tswl(Wb.ttk(n, ts), l1, l2, h) == True{} : Bool}:
  Wb.tsw.tk(n, ts, l1, l2, h, Arr.BP.and.l(Hb.tsw(ts, l1, l2, h), Bool.and(Dc.beq(fin, Dc.isnilF(fs)), Dc.wfg(fs, St.tsem(ts, h), Q)), w))

# Exported: the block's tokens fit h (for its last slice, hblock's CL.eq)
def MU.wt(+l1: List<&2, Nat>, +l2: List<&2, Nat>, +ts: List<&2, St.Tk>, +fin: Bool, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +h: List<&2, U32>, +Q: Nat, +w: {mwf(MU{l1, l2, ts, fin, o, fs, ps}, h, Q) == True{} : Bool}) -> {Hb.tsw(ts, l1, l2, h) == True{} : Bool}:
  Arr.BP.and.l(Hb.tsw(ts, l1, l2, h), Bool.and(Dc.beq(fin, Dc.isnilF(fs)), Dc.wfg(fs, St.tsem(ts, h), Q)), w)

# Exported: the block's end: its tokens and end of block read, the model
# is before the next header, after the tokens' bytes
def MU.end.enc(+l1: List<&2, Nat>, +l2: List<&2, Nat>, +ts: List<&2, St.Tk>, +fin: Bool, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>) -> {menc(MU{l1, l2, ts, fin, o, fs, ps}) == S.app(St.encts(l1, l2, ts), menc(MH{o, fs, ps})) : List<&2, Bool>}:
  {==}

def MU.end.sem(+l1: List<&2, Nat>, +l2: List<&2, Nat>, +ts: List<&2, St.Tk>, +fin: Bool, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +h: List<&2, U32>) -> {msem(MU{l1, l2, ts, fin, o, fs, ps}, h) == msem(MH{o, fs, ps}, St.tsem(ts, h)) : List<&2, U32>}:
  {==}

def MU.end.wf(+l1: List<&2, Nat>, +l2: List<&2, Nat>, +ts: List<&2, St.Tk>, +fin: Bool, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +h: List<&2, U32>, +Q: Nat, +w: {mwf(MU{l1, l2, ts, fin, o, fs, ps}, h, Q) == True{} : Bool}) -> {mwf(MH{o, fs, ps}, St.tsem(ts, h), Q) == True{} : Bool}:
  +B = Dc.beq(fin, Dc.isnilF(fs))
  Arr.BP.and.r(B, Dc.wfg(fs, St.tsem(ts, h), Q), Arr.BP.and.r(Hb.tsw(ts, l1, l2, h), Bool.and(B, Dc.wfg(fs, St.tsem(ts, h), Q)), w))

# Exported: BFINAL says whether blocks follow (the window's last flag)
def MU.fin(+l1: List<&2, Nat>, +l2: List<&2, Nat>, +ts: List<&2, St.Tk>, +fin: Bool, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +h: List<&2, U32>, +Q: Nat, +w: {mwf(MU{l1, l2, ts, fin, o, fs, ps}, h, Q) == True{} : Bool}) -> {Dc.beq(fin, Dc.isnilF(fs)) == True{} : Bool}:
  +B = Dc.beq(fin, Dc.isnilF(fs))
  Arr.BP.and.l(B, Dc.wfg(fs, St.tsem(ts, h), Q), Arr.BP.and.r(Hb.tsw(ts, l1, l2, h), Bool.and(B, Dc.wfg(fs, St.tsem(ts, h), Q)), w))

# Fixed-code blocks
# -----------------

# Exported: a fixed block's 3 header bits read, the model is inside it
# under the fixed codes
def MF.enc(+fin: Bool, +ts: List<&2, St.Tk>, +o: Nat, +r: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>) -> {menc(MH{o, Con{St.Fb{fin, St.BF{ts}}, r}, ps}) == S.app([fin, True{}, False{}], menc(MU{St.fixlit(), St.fixdst(), ts, fin, Nat.add(o, S.blen(St.encb(fin, o, St.BF{ts}))), r, St.tlP(ps)})) : List<&2, Bool>}:
  RB.app.assoc([fin, True{}, False{}], St.encts(St.fixlit(), St.fixdst(), ts), St.encp(r, St.tlP(ps), Nat.add(o, S.blen(St.encb(fin, o, St.BF{ts})))))

def MF.sem(+fin: Bool, +ts: List<&2, St.Tk>, +o: Nat, +r: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +h: List<&2, U32>) -> {msem(MH{o, Con{St.Fb{fin, St.BF{ts}}, r}, ps}, h) == msem(MU{St.fixlit(), St.fixdst(), ts, fin, Nat.add(o, S.blen(St.encb(fin, o, St.BF{ts}))), r, St.tlP(ps)}, h) : List<&2, U32>}:
  {==}

def MF.wf(+fin: Bool, +ts: List<&2, St.Tk>, +o: Nat, +r: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +h: List<&2, U32>, +Q: Nat, +w: {mwf(MH{o, Con{St.Fb{fin, St.BF{ts}}, r}, ps}, h, Q) == True{} : Bool}) -> {mwf(MU{St.fixlit(), St.fixdst(), ts, fin, Nat.add(o, S.blen(St.encb(fin, o, St.BF{ts}))), r, St.tlP(ps)}, h, Q) == True{} : Bool}:
  +wr = Dc.wf.r(fin, St.BF{ts}, r, h, Q, w)
  Arr.BP.and.mk(Hb.tsw(ts, St.fixlit(), St.fixdst(), h), Bool.and(Dc.beq(fin, Dc.isnilF(r)), Dc.wfg(r, St.tsem(ts, h), Q)),
    Dc.ok.F(ts, h, Q, Dc.wf.l(fin, St.BF{ts}, r, h, Q, w)), wr)

# Stored blocks
# -------------

# Exported: a stored block's header read (its 3 bits, the padding, LEN,
# NLEN), the model is inside it with its bytes left
def MS.enc(+fin: Bool, +bs: List<&2, U32>, +o: Nat, +r: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>) -> {menc(MH{o, Con{St.Fb{fin, St.BS{bs}}, r}, ps}) == S.app([fin, False{}, False{}], S.app(St.hdP(ps), S.app(S.bitsn(16n, U32.from_nat(St.lenb(bs))), S.app(S.bitsn(16n, U32.xor(U32.from_nat(St.lenb(bs)), 65535)), menc(MS{bs, fin, Nat.add(o, S.blen(St.encb(fin, o, St.BS{bs}))), r, St.tlP(ps)}))))) : List<&2, Bool>}:
  Wa.as5([fin, False{}, False{}], St.hdP(ps), S.bitsn(16n, U32.from_nat(St.lenb(bs))), S.bitsn(16n, U32.xor(U32.from_nat(St.lenb(bs)), 65535)), S.bbits(bs), St.encp(r, St.tlP(ps), Nat.add(o, S.blen(St.encb(fin, o, St.BS{bs})))))

def MS.sem(+fin: Bool, +bs: List<&2, U32>, +o: Nat, +r: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +h: List<&2, U32>) -> {msem(MH{o, Con{St.Fb{fin, St.BS{bs}}, r}, ps}, h) == msem(MS{bs, fin, Nat.add(o, S.blen(St.encb(fin, o, St.BS{bs}))), r, St.tlP(ps)}, h) : List<&2, U32>}:
  {==}

def MS.wf(+fin: Bool, +bs: List<&2, U32>, +o: Nat, +r: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +h: List<&2, U32>, +Q: Nat, +w: {mwf(MH{o, Con{St.Fb{fin, St.BS{bs}}, r}, ps}, h, Q) == True{} : Bool}) -> {mwf(MS{bs, fin, Nat.add(o, S.blen(St.encb(fin, o, St.BS{bs}))), r, St.tlP(ps)}, h, Q) == True{} : Bool}:
  +L = Nat.is_eq(S.val(S.bitsn(16n, U32.from_nat(St.lenb(bs)))), St.lenb(bs))
  Arr.BP.and.mk(Dc.bok(bs), Bool.and(Dc.beq(fin, Dc.isnilF(r)), Dc.wfg(r, St.onto(bs, h), Q)),
    Arr.BP.and.l(Dc.bok(bs), L, Dc.wf.l(fin, St.BS{bs}, r, h, Q, w)), Dc.wf.r(fin, St.BS{bs}, r, h, Q, w))

# Exported: LEN holds the block's length (16 bits)
def MS.len(+fin: Bool, +bs: List<&2, U32>, +o: Nat, +r: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +h: List<&2, U32>, +Q: Nat, +w: {mwf(MH{o, Con{St.Fb{fin, St.BS{bs}}, r}, ps}, h, Q) == True{} : Bool}) -> {Nat.is_eq(S.val(S.bitsn(16n, U32.from_nat(St.lenb(bs)))), St.lenb(bs)) == True{} : Bool}:
  Arr.BP.and.r(Dc.bok(bs), Nat.is_eq(S.val(S.bitsn(16n, U32.from_nat(St.lenb(bs)))), St.lenb(bs)), Dc.wf.l(fin, St.BS{bs}, r, h, Q, w))

# Exported: a stored block's end (no bytes left): before the next header
def MS.end.enc(+fin: Bool, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>) -> {menc(MS{[], fin, o, fs, ps}) == menc(MH{o, fs, ps}) : List<&2, Bool>}:
  {==}

def MS.end.sem(+fin: Bool, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +h: List<&2, U32>) -> {msem(MS{[], fin, o, fs, ps}, h) == msem(MH{o, fs, ps}, h) : List<&2, U32>}:
  {==}

def MS.end.wf(+fin: Bool, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +h: List<&2, U32>, +Q: Nat, +w: {mwf(MS{[], fin, o, fs, ps}, h, Q) == True{} : Bool}) -> {mwf(MH{o, fs, ps}, h, Q) == True{} : Bool}:
  Arr.BP.and.r(Dc.beq(fin, Dc.isnilF(fs)), Dc.wfg(fs, h, Q), Arr.BP.and.r(Dc.bok([]), Bool.and(Dc.beq(fin, Dc.isnilF(fs)), Dc.wfg(fs, h, Q)), w))

# Dynamic-code blocks
# -------------------

# Exported: a dynamic block's header read (3 bits, HLIT, HDIST, HCLEN, the
# code-length lengths, the run-length tokens), the model is inside it
# under its codes lit, dst
def MD.enc(+fin: Bool, +nl: Nat, +nd: Nat, +nc: Nat, +cl: List<&2, Nat>, +rle: List<&2, St.Rt>, +lit: List<&2, Nat>, +dst: List<&2, Nat>, +ts: List<&2, St.Tk>, +o: Nat, +r: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>) -> {menc(MH{o, Con{St.Fb{fin, St.BD{nl, nd, nc, cl, rle, lit, dst, ts}}, r}, ps}) == S.app([fin, False{}, True{}], S.app(S.bitsn(5n, U32.from_nat(Nat.sub(nl, 257n))), S.app(S.bitsn(5n, U32.from_nat(Nat.sub(nd, 1n))), S.app(S.bitsn(4n, U32.from_nat(Nat.sub(nc, 4n))), S.app(St.enccl(nc, 0n, cl), S.app(St.encr(cl, rle), menc(MU{lit, dst, ts, fin, Nat.add(o, S.blen(St.encb(fin, o, St.BD{nl, nd, nc, cl, rle, lit, dst, ts}))), r, St.tlP(ps)}))))))) : List<&2, Bool>}:
  Wa.as7([fin, False{}, True{}], S.bitsn(5n, U32.from_nat(Nat.sub(nl, 257n))), S.bitsn(5n, U32.from_nat(Nat.sub(nd, 1n))), S.bitsn(4n, U32.from_nat(Nat.sub(nc, 4n))), St.enccl(nc, 0n, cl), St.encr(cl, rle), St.encts(lit, dst, ts), St.encp(r, St.tlP(ps), Nat.add(o, S.blen(St.encb(fin, o, St.BD{nl, nd, nc, cl, rle, lit, dst, ts})))))

def MD.sem(+fin: Bool, +nl: Nat, +nd: Nat, +nc: Nat, +cl: List<&2, Nat>, +rle: List<&2, St.Rt>, +lit: List<&2, Nat>, +dst: List<&2, Nat>, +ts: List<&2, St.Tk>, +o: Nat, +r: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +h: List<&2, U32>) -> {msem(MH{o, Con{St.Fb{fin, St.BD{nl, nd, nc, cl, rle, lit, dst, ts}}, r}, ps}, h) == msem(MU{lit, dst, ts, fin, Nat.add(o, S.blen(St.encb(fin, o, St.BD{nl, nd, nc, cl, rle, lit, dst, ts}))), r, St.tlP(ps)}, h) : List<&2, U32>}:
  {==}

# Exported: its header is well formed (hdyn's dbw)
def MD.dbw(+fin: Bool, +nl: Nat, +nd: Nat, +nc: Nat, +cl: List<&2, Nat>, +rle: List<&2, St.Rt>, +lit: List<&2, Nat>, +dst: List<&2, Nat>, +ts: List<&2, St.Tk>, +o: Nat, +r: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +h: List<&2, U32>, +Q: Nat, +w: {mwf(MH{o, Con{St.Fb{fin, St.BD{nl, nd, nc, cl, rle, lit, dst, ts}}, r}, ps}, h, Q) == True{} : Bool}) -> {Hy.dbw(nl, nd, nc, cl, rle, lit, dst, Q) == True{} : Bool}:
  Arr.BP.and.l(Hy.dbw(nl, nd, nc, cl, rle, lit, dst, Q), Hb.tsw(ts, lit, dst, h), Dc.wf.l(fin, St.BD{nl, nd, nc, cl, rle, lit, dst, ts}, r, h, Q, w))

# a dynamic block has at most 286 literal/length codes (stream.bend's bx)
def MD.n287(+fin: Bool, +nl: Nat, +nd: Nat, +nc: Nat, +cl: List<&2, Nat>, +rle: List<&2, St.Rt>, +lit: List<&2, Nat>, +dst: List<&2, Nat>, +ts: List<&2, St.Tk>, +o: Nat, +r: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +h: List<&2, U32>, +Q: Nat, +w: {mwf(MH{o, Con{St.Fb{fin, St.BD{nl, nd, nc, cl, rle, lit, dst, ts}}, r}, ps}, h, Q) == True{} : Bool}) -> {Nat.is_lt(nl, 287n) == True{} : Bool}:
  Arr.BP.and.l(Nat.is_lt(nl, 287n), Bool.and(St.r16(rle), St.tsx(ts)), Arr.BP.and.r(Dc.okc(St.BD{nl, nd, nc, cl, rle, lit, dst, ts}, h, Q), St.bx(St.BD{nl, nd, nc, cl, rle, lit, dst, ts}), Arr.BP.and.l(Dc.okb(St.BD{nl, nd, nc, cl, rle, lit, dst, ts}, h, Q), Bool.and(Dc.beq(fin, Dc.isnilF(r)), Dc.wfg(r, St.bsem(St.BD{nl, nd, nc, cl, rle, lit, dst, ts}, h), Q)), w)))

# its tokens have no length code 284 with extra bits 31 (stream.bend's bx)
def MD.tsx(+fin: Bool, +nl: Nat, +nd: Nat, +nc: Nat, +cl: List<&2, Nat>, +rle: List<&2, St.Rt>, +lit: List<&2, Nat>, +dst: List<&2, Nat>, +ts: List<&2, St.Tk>, +o: Nat, +r: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +h: List<&2, U32>, +Q: Nat, +w: {mwf(MH{o, Con{St.Fb{fin, St.BD{nl, nd, nc, cl, rle, lit, dst, ts}}, r}, ps}, h, Q) == True{} : Bool}) -> {St.tsx(ts) == True{} : Bool}:
  Arr.BP.and.r(St.r16(rle), St.tsx(ts), Arr.BP.and.r(Nat.is_lt(nl, 287n), Bool.and(St.r16(rle), St.tsx(ts)), Arr.BP.and.r(Dc.okc(St.BD{nl, nd, nc, cl, rle, lit, dst, ts}, h, Q), St.bx(St.BD{nl, nd, nc, cl, rle, lit, dst, ts}), Arr.BP.and.l(Dc.okb(St.BD{nl, nd, nc, cl, rle, lit, dst, ts}, h, Q), Bool.and(Dc.beq(fin, Dc.isnilF(r)), Dc.wfg(r, St.bsem(St.BD{nl, nd, nc, cl, rle, lit, dst, ts}, h), Q)), w))))

# its run-length tokens open with no repeat (stream.bend's bx)
def MD.r16(+fin: Bool, +nl: Nat, +nd: Nat, +nc: Nat, +cl: List<&2, Nat>, +rle: List<&2, St.Rt>, +lit: List<&2, Nat>, +dst: List<&2, Nat>, +ts: List<&2, St.Tk>, +o: Nat, +r: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +h: List<&2, U32>, +Q: Nat, +w: {mwf(MH{o, Con{St.Fb{fin, St.BD{nl, nd, nc, cl, rle, lit, dst, ts}}, r}, ps}, h, Q) == True{} : Bool}) -> {St.r16(rle) == True{} : Bool}:
  Arr.BP.and.l(St.r16(rle), St.tsx(ts), Arr.BP.and.r(Nat.is_lt(nl, 287n), Bool.and(St.r16(rle), St.tsx(ts)), Arr.BP.and.r(Dc.okc(St.BD{nl, nd, nc, cl, rle, lit, dst, ts}, h, Q), St.bx(St.BD{nl, nd, nc, cl, rle, lit, dst, ts}), Arr.BP.and.l(Dc.okb(St.BD{nl, nd, nc, cl, rle, lit, dst, ts}, h, Q), Bool.and(Dc.beq(fin, Dc.isnilF(r)), Dc.wfg(r, St.bsem(St.BD{nl, nd, nc, cl, rle, lit, dst, ts}, h), Q)), w))))

def MF.tsx(+fin: Bool, +ts: List<&2, St.Tk>, +o: Nat, +r: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +h: List<&2, U32>, +Q: Nat, +w: {mwf(MH{o, Con{St.Fb{fin, St.BF{ts}}, r}, ps}, h, Q) == True{} : Bool}) -> {St.tsx(ts) == True{} : Bool}:
  Arr.BP.and.r(Dc.okc(St.BF{ts}, h, Q), St.bx(St.BF{ts}), Arr.BP.and.l(Dc.okb(St.BF{ts}, h, Q), Bool.and(Dc.beq(fin, Dc.isnilF(r)), Dc.wfg(r, St.bsem(St.BF{ts}, h), Q)), w))

def MD.wf(+fin: Bool, +nl: Nat, +nd: Nat, +nc: Nat, +cl: List<&2, Nat>, +rle: List<&2, St.Rt>, +lit: List<&2, Nat>, +dst: List<&2, Nat>, +ts: List<&2, St.Tk>, +o: Nat, +r: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +h: List<&2, U32>, +Q: Nat, +w: {mwf(MH{o, Con{St.Fb{fin, St.BD{nl, nd, nc, cl, rle, lit, dst, ts}}, r}, ps}, h, Q) == True{} : Bool}) -> {mwf(MU{lit, dst, ts, fin, Nat.add(o, S.blen(St.encb(fin, o, St.BD{nl, nd, nc, cl, rle, lit, dst, ts}))), r, St.tlP(ps)}, h, Q) == True{} : Bool}:
  Arr.BP.and.mk(Hb.tsw(ts, lit, dst, h), Bool.and(Dc.beq(fin, Dc.isnilF(r)), Dc.wfg(r, St.tsem(ts, h), Q)),
    Arr.BP.and.r(Hy.dbw(nl, nd, nc, cl, rle, lit, dst, Q), Hb.tsw(ts, lit, dst, h), Dc.wf.l(fin, St.BD{nl, nd, nc, cl, rle, lit, dst, ts}, r, h, Q, w)), Dc.wf.r(fin, St.BD{nl, nd, nc, cl, rle, lit, dst, ts}, r, h, Q, w))

# Stored data
# -----------

# a stored block's bytes split at n: bits, bytes onto a history, bytes
def bb.sp(n: Nat, +bs: List<&2, U32>) -> {S.bbits(bs) == S.app(S.bbits(Wo.tk(n, bs)), S.bbits(Wo.dp(n, bs))) : List<&2, Bool>}:
  match n bs:
    case 0n bs:
      {==}
    case 1n+(+p) Nil{}:
      {==}
    case 1n+(+p) Con{+x, +t}:
      Equal.trans(List<&2, Bool>, S.app(S.bitsn(8n, x), S.bbits(t)), S.app(S.bitsn(8n, x), S.app(S.bbits(Wo.tk(p, t)), S.bbits(Wo.dp(p, t)))), S.app(S.app(S.bitsn(8n, x), S.bbits(Wo.tk(p, t))), S.bbits(Wo.dp(p, t))),
        Equal.cong(List<&2, Bool>, List<&2, Bool>, y => S.app(S.bitsn(8n, x), y), S.bbits(t), S.app(S.bbits(Wo.tk(p, t)), S.bbits(Wo.dp(p, t))), bb.sp(p, t)),
        Equal.sym(List<&2, Bool>, S.app(S.app(S.bitsn(8n, x), S.bbits(Wo.tk(p, t))), S.bbits(Wo.dp(p, t))), S.app(S.bitsn(8n, x), S.app(S.bbits(Wo.tk(p, t)), S.bbits(Wo.dp(p, t)))), RB.app.assoc(S.bitsn(8n, x), S.bbits(Wo.tk(p, t)), S.bbits(Wo.dp(p, t)))))

def on.sp(n: Nat, +bs: List<&2, U32>, +h: List<&2, U32>) -> {St.onto(bs, h) == St.onto(Wo.dp(n, bs), St.onto(Wo.tk(n, bs), h)) : List<&2, U32>}:
  match n bs:
    case 0n bs:
      {==}
    case 1n+(+p) Nil{}:
      {==}
    case 1n+(+p) Con{+x, +t}:
      on.sp(p, t, Con{x, h})

def bok.dp(n: Nat, +bs: List<&2, U32>, +w: {Dc.bok(bs) == True{} : Bool}) -> {Dc.bok(Wo.dp(n, bs)) == True{} : Bool}:
  match n bs:
    case 0n bs:
      w
    case 1n+(+p) Nil{}:
      {==}
    case 1n+(+p) Con{+x, +t}:
      bok.dp(p, t, Arr.BP.and.r(U32.is_eq(U32.and(x, 255), x), Dc.bok(t), w))

def bok.tk(n: Nat, +bs: List<&2, U32>, +w: {Dc.bok(bs) == True{} : Bool}) -> {Dc.bok(Wo.tk(n, bs)) == True{} : Bool}:
  match n bs:
    case 0n bs:
      {==}
    case 1n+(+p) Nil{}:
      {==}
    case 1n+(+p) Con{+x, +t}:
      Arr.BP.and.mk(U32.is_eq(U32.and(x, 255), x), Dc.bok(Wo.tk(p, t)), Arr.BP.and.l(U32.is_eq(U32.and(x, 255), x), Dc.bok(t), w), bok.tk(p, t, Arr.BP.and.r(U32.is_eq(U32.and(x, 255), x), Dc.bok(t), w)))

# Exported: the first n of bs are n bytes when bs has n or more
def tkb.len(n: Nat, +bs: List<&2, U32>, +h: {Nat.is_lt(St.lenb(bs), n) == False{} : Bool}) -> {St.lenb(Wo.tk(n, bs)) == n : Nat}:
  match n bs:
    case 0n bs:
      {==}
    case 1n+(+p) Nil{}:
      Arr.C1.Bool.clash.tf({St.lenb(Wo.tk(1n+p, [])) == 1n+p : Nat}, h)
    case 1n+(+p) Con{+x, +t}:
      Equal.cong(Nat, Nat, z => 1n+z, St.lenb(Wo.tk(p, t)), p, tkb.len(p, t, h))

# Exported: n bytes of a stored block read (their bits), the model goes on
# with the rest
def MS.D.enc(+n: Nat, +bs: List<&2, U32>, +fin: Bool, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>) -> {menc(MS{bs, fin, o, fs, ps}) == S.app(S.bbits(Wo.tk(n, bs)), menc(MS{Wo.dp(n, bs), fin, o, fs, ps})) : List<&2, Bool>}:
  +A = S.bbits(Wo.tk(n, bs))
  +B = S.bbits(Wo.dp(n, bs))
  +X = St.encp(fs, ps, o)
  Equal.trans(List<&2, Bool>, S.app(S.bbits(bs), X), S.app(S.app(A, B), X), S.app(A, S.app(B, X)),
    Equal.cong(List<&2, Bool>, List<&2, Bool>, x => S.app(x, X), S.bbits(bs), S.app(A, B), bb.sp(n, bs)),
    RB.app.assoc(A, B, X))

def MS.D.sem(+n: Nat, +bs: List<&2, U32>, +fin: Bool, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +h: List<&2, U32>) -> {msem(MS{bs, fin, o, fs, ps}, h) == msem(MS{Wo.dp(n, bs), fin, o, fs, ps}, St.onto(Wo.tk(n, bs), h)) : List<&2, U32>}:
  Equal.cong(List<&2, U32>, List<&2, U32>, x => St.sem(fs, x), St.onto(bs, h), St.onto(Wo.dp(n, bs), St.onto(Wo.tk(n, bs), h)), on.sp(n, bs, h))

def MS.D.wf(+n: Nat, +bs: List<&2, U32>, +fin: Bool, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +h: List<&2, U32>, +Q: Nat, +w: {mwf(MS{bs, fin, o, fs, ps}, h, Q) == True{} : Bool}) -> {mwf(MS{Wo.dp(n, bs), fin, o, fs, ps}, St.onto(Wo.tk(n, bs), h), Q) == True{} : Bool}:
  +B = Dc.beq(fin, Dc.isnilF(fs))
  +H2 = St.onto(Wo.dp(n, bs), St.onto(Wo.tk(n, bs), h))
  +w1 = Arr.BP.and.l(Dc.bok(bs), Bool.and(B, Dc.wfg(fs, St.onto(bs, h), Q)), w)
  +w2 = Arr.BP.and.r(Dc.bok(bs), Bool.and(B, Dc.wfg(fs, St.onto(bs, h), Q)), w)
  +wb = Arr.BP.and.l(B, Dc.wfg(fs, St.onto(bs, h), Q), w2)
  +wg = Arr.BP.and.r(B, Dc.wfg(fs, St.onto(bs, h), Q), w2)
  +wg2 = Equal.trans(Bool, Dc.wfg(fs, H2, Q), Dc.wfg(fs, St.onto(bs, h), Q), True{},
    Equal.cong(List<&2, U32>, Bool, x => Dc.wfg(fs, x, Q), H2, St.onto(bs, h), Equal.sym(List<&2, U32>, St.onto(bs, h), H2, on.sp(n, bs, h))), wg)
  Arr.BP.and.mk(Dc.bok(Wo.dp(n, bs)), Bool.and(B, Dc.wfg(fs, H2, Q)), bok.dp(n, bs, w1),
    Arr.BP.and.mk(B, Dc.wfg(fs, H2, Q), wb, wg2))

# Exported: the n bytes read are bytes (for decoder.bend's sg.scp)
def MS.D.b8(+n: Nat, +bs: List<&2, U32>, +fin: Bool, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +h: List<&2, U32>, +Q: Nat, +w: {mwf(MS{bs, fin, o, fs, ps}, h, Q) == True{} : Bool}) -> {Dc.b8(Wo.tk(n, bs)) == Wo.tk(n, bs) : List<&2, U32>}:
  Dc.bok.b8(Wo.tk(n, bs), bok.tk(n, bs, Arr.BP.and.l(Dc.bok(bs), Bool.and(Dc.beq(fin, Dc.isnilF(fs)), Dc.wfg(fs, St.onto(bs, h), Q)), w)))

# Exported: BFINAL says whether blocks follow (stored)
def MS.fin(+bs: List<&2, U32>, +fin: Bool, +o: Nat, +fs: List<&2, St.Fb>, +ps: List<&2, List<&2, Bool>>, +h: List<&2, U32>, +Q: Nat, +w: {mwf(MS{bs, fin, o, fs, ps}, h, Q) == True{} : Bool}) -> {Dc.beq(fin, Dc.isnilF(fs)) == True{} : Bool}:
  +B = Dc.beq(fin, Dc.isnilF(fs))
  Arr.BP.and.l(B, Dc.wfg(fs, St.onto(bs, h), Q), Arr.BP.and.r(Dc.bok(bs), Bool.and(B, Dc.wfg(fs, St.onto(bs, h), Q)), w))

# The end
# -------

# Exported: past the final block no blocks are left
def fin.nil(+fs: List<&2, St.Fb>, +w: {Dc.beq(True{}, Dc.isnilF(fs)) == True{} : Bool}) -> {fs == [] : List<&2, St.Fb>}:
  match fs:
    case Nil{}:
      {==}
    case Con{+f, +r}:
      Arr.C1.Bool.clash.ft({Con{f, r} == [] : List<&2, St.Fb>}, w)

# Exported: before a header with no blocks left: no bits, the history is
# the output
def MH.end.enc(+o: Nat, +ps: List<&2, List<&2, Bool>>) -> {menc(MH{o, [], ps}) == [] : List<&2, Bool>}:
  {==}

def MH.end.sem(+o: Nat, +ps: List<&2, List<&2, Bool>>, +h: List<&2, U32>) -> {msem(MH{o, [], ps}, h) == h : List<&2, U32>}:
  {==}
