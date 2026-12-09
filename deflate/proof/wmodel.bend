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
