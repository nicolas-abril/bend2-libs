# Proofs of LAWS.bend, one def per law. The lemmas are in proof/; what each
# file proves, and how the implementation phase uses them, is in
# PAR-PLAN.md.
import Base
import ./LAWS.bend as Laws
import ./specx.bend as X
import ../deflate/SPEC.bend as S
import ./proof/run.bend as Rn
import ./proof/sz.bend as Z
import ./proof/pext.bend as Pe
import ./proof/dist.bend as Di
import ./proof/win.bend as Wn
import ./proof/subst.bend as Sb
import ./proof/valid.bend as Va
import ./proof/back.bend as Bk
import ./proof/mem.bend as Mm
import ./proof/crcc.bend as Cc

def blocks.ok0(+lo: U32, +o: List<&2, U32>, +bits: List<&2, Bool>, +o2: List<&2, U32>, +rest: List<&2, Bool>, +kd: S.Blocks<o, bits, o2, rest>, +ha: {X.allok(lo, o) == True{} : Bool}) -> {X.allok(lo, o2) == True{} : Bool}:
  Va.blocks.ok(1n+Z.bsz(o, bits, o2, rest, kd), lo, o, bits, o2, rest, kd, ha, Rn.lt.self(Z.bsz(o, bits, o2, rest, kd)))

def run.ok0(+lo: U32, +o: List<&2, U32>, +bits: List<&2, Bool>, +o2: List<&2, U32>, +rest: List<&2, Bool>, +r: X.Run<o, bits, o2, rest>, +ha: {X.allok(lo, o) == True{} : Bool}) -> {X.allok(lo, o2) == True{} : Bool}:
  Va.run.ok(1n+X.rlen(o, bits, o2, rest, r), lo, o, bits, o2, rest, r, ha, Rn.lt.self(X.rlen(o, bits, o2, rest, r)))

def blocks.ib0(+o: List<&2, U32>, +bits: List<&2, Bool>, +o2: List<&2, U32>, +rest: List<&2, Bool>, +kd: S.Blocks<o, bits, o2, rest>, +hb: {S.is_bytes(o) == True{} : Bool}) -> {S.is_bytes(o2) == True{} : Bool}:
  Va.blocks.ib(1n+Z.bsz(o, bits, o2, rest, kd), o, bits, o2, rest, kd, hb, Rn.lt.self(Z.bsz(o, bits, o2, rest, kd)))

def Laws.blocks_split(out, bits, out2, rest, v, n, hn):
  Rn.split(n, out, bits, out2, rest, v, hn)

def Laws.blocks_join(out, bits, mid, b2, out2, rest, r, k):
  Rn.join0(out, bits, mid, b2, out2, rest, r, k)

def Laws.run_app(out, bits, mid, b2, out2, rest, r, k):
  Rn.app0(out, bits, mid, b2, out2, rest, r, k)

def Laws.blocks_ext(h, o, bits, o2, rest, kd):
  Pe.blocks.ext0(h, o, bits, o2, rest, kd)

def Laws.run_ext(h, o, bits, o2, rest, r):
  Pe.run.ext0(h, o, bits, o2, rest, r)

def Laws.blocks_grow(o, bits, o2, rest, kd):
  Pe.blocks.grow0(o, bits, o2, rest, kd)

def Laws.run_grow(o, bits, o2, rest, r):
  Pe.run.grow0(o, bits, o2, rest, r)

def Laws.dist_le(dc, f, b3, b4, hd, fb):
  Di.dist.le(dc, f, b3, b4, hd, fb)

def Laws.blocks_window(h, o, bits, o2, rest, kd, hw):
  Wn.blocks.win0(h, o, bits, o2, rest, kd, hw)

def Laws.run_window(h, o, bits, o2, rest, r, hw):
  Wn.run.win0(h, o, bits, o2, rest, r, hw)

def Laws.blocks_subst(w, m, bits, m2, rest, kd):
  Sb.blocks.mk0(w, m, bits, m2, rest, kd)

def Laws.run_subst(w, m, bits, m2, rest, r):
  Sb.run.mk0(w, m, bits, m2, rest, r)

def Laws.blocks_unsubst(w, m, o, eo, bits, o2, rest, kd):
  Sb.blocks.sb(w, m, o, eo, bits, o2, rest, kd)

def Laws.run_unsubst(w, m, o, eo, bits, o2, rest, r):
  Sb.run.sb(w, m, o, eo, bits, o2, rest, r)

def Laws.marks_resolve(w, n, hn, hb):
  Va.marks.res(w, n, hn, hb)

def Laws.blocks_back(h, o, bits, o2, rest, kd, lo, hJ, z, eW, hz):
  Bk.blocks.back0(h, o, bits, o2, rest, kd, lo, hJ, z, eW, hz)

def Laws.blocks_valid(lo, o, bits, o2, rest, kd, ha):
  blocks.ok0(lo, o, bits, o2, rest, kd, ha)

def Laws.run_valid(lo, o, bits, o2, rest, r, ha):
  run.ok0(lo, o, bits, o2, rest, r, ha)

def Laws.blocks_bytes(o, bits, o2, rest, kd, hb):
  blocks.ib0(o, bits, o2, rest, kd, hb)

def Laws.run_back(h, o, bits, o2, rest, r, lo, hJ, z, eW, hz):
  Bk.run.back0(h, o, bits, o2, rest, r, lo, hJ, z, eW, hz)

def Laws.member_reset(bytes, out, tail, v, h):
  Mm.reset(bytes, out, tail, v, h)

def Laws.members_split(b, out, t, k, n, hn):
  Mm.split(n, b, out, t, k, hn)

def Laws.members_join(b, o1, r, o2, t, k1, k2):
  Mm.join0(b, o1, r, o2, t, k1, k2)

def Laws.gzip_members(b, out, g):
  Mm.gzip.members0(b, out, g)

def Laws.crc_combine(prior, xs, ys):
  Cc.COMB(prior, xs, ys)
