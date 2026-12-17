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
import ./proof/plan.bend as Pp
import ./proof/resolve.bend as Rv
# the decoder lemmas (PAR-PLAN.md 3): no law names them yet; imported so
# this gate checks them
import ./proof/aseg.bend as As
import ./proof/aview.bend as Av
import ./proof/pair.bend as Pr
import ./proof/planes.bend as Pn
import ./proof/plst.bend as Ps
import ./proof/accept.bend as Ac
import ./proof/rest.bend as Rs
import ./proof/sfx.bend as Sx
import ./proof/pinv.bend as Pv
import ./proof/accr.bend as Ar
import ./proof/pbytes.bend as Pb
import ./proof/accw.bend as Aw
import ./proof/pharr.bend as Ph
import ./proof/accs.bend as Acs
import ./proof/mstart.bend as Mst
import ./proof/segm.bend as Sgm
import ./proof/chstep2.bend as Chs
# the redesigned decoder, par/ (PAR-PLAN.md): what is proved of it so far
import ./par/proof/lrep.bend as Lr
import ./par/proof/lcopy.bend as Lc
import ./par/proof/lloop.bend as Ll
import ./par/proof/lstored.bend as Ls
import ./par/proof/lhuf.bend as Lh
import ./par/proof/lstep.bend as Lt
import ./par/proof/lseg.bend as Lg
import ./par/proof/lcomb.bend as Lco
import ./par/proof/lres.bend as Lrs
import ./par/proof/ltab.bend as Ltb
import ./par/proof/lnext.bend as Lnx
import ./par/proof/lcrc.bend as Lcr
import ./par/proof/lstart.bend as Lst
import ./par/proof/lchunk.bend as Lch
import ./par/proof/lchk.bend as Lck
import ./par/proof/lgr.bend as Lgr
import ./par/proof/lmb.bend as Lmb
import ./par/proof/lspec.bend as Lsp
import ./par/proof/lev.bend as Lev
import ./par/proof/lpk.bend as Lpk
import ./par/proof/lacc.bend as Lac
import ./par/proof/linvx.bend as Lix
import ./par/proof/lja.bend as Lja
import ./par/proof/lac.bend as Lac1
import ./par/proof/lcut.bend as Lct
import ./par/proof/lmove.bend as Lmv
import ./par/proof/lfin.bend as Lfi
import ./par/proof/lres1.bend as Lrs1
import ./par/proof/lview.bend as Lvw
import ./par/proof/lstepn.bend as Lsn
import ./par/proof/lround.bend as Lro
import ./par/proof/lplace.bend as Lpl
import ./par/proof/lfr.bend as Lfr
import ./par/proof/ltb.bend as Ltc
import ./par/proof/lfl.bend as Lfl
import ./par/proof/lfz.bend as Lfz
import ./par/proof/lfs.bend as Lfs
import ./par/proof/lfg.bend as Lfg
import ./par/proof/lfh.bend as Lfh
import ./par/proof/lfm.bend as Lfm
import ./par/proof/lfx.bend as Lfx
import ./par/proof/lgx.bend as Lgx
import ./par/proof/lbad.bend as Lbad
import ./par/proof/lvk.bend as Lvk
import ./par/proof/lft.bend as Lft
import ./par/proof/lend.bend as Lend
import ./par/proof/lmono.bend as Lmono
import ./par/proof/lmseg.bend as Lmseg
import ./par/proof/lmstep.bend as Lmstep
import ./par/proof/ladv.bend as Ladv
import ./par/proof/lons.bend as Lons
import ./par/proof/ladvn.bend as Ladvn
import ./par/proof/lrnd.bend as Lrnd
import ./par/proof/lswp.bend as Lswp
import ./par/proof/lswp2.bend as Lswp2
import ./par/proof/lnfl.bend as Lnfl
import ./par/proof/lhq.bend as Lhq
import ./par/proof/lrnx.bend as Lrnx
import ./par/proof/lhit1.bend as Lhit1
import ./par/proof/lhit2.bend as Lhit2
import ./par/proof/lhit3.bend as Lhit3
import ./par/proof/lful1.bend as Lful1
import ./par/proof/lful2.bend as Lful2
import ./par/proof/lful3.bend as Lful3
import ./par/proof/lmt1.bend as Lmt1
import ./par/proof/lmt2.bend as Lmt2
import ./par/proof/lmt3.bend as Lmt3
import ./par/proof/lkh.bend as Lkh
import ./par/proof/ljr1.bend as Ljr1
import ./par/proof/lmt4.bend as Lmt4
import ./par/proof/ljr2.bend as Ljr2
import ./par/proof/ljr3.bend as Ljr3
import ./par/proof/lnx1.bend as Lnx1
import ./par/proof/lnx2.bend as Lnx2
import ./par/proof/lkey.bend as Lkey
import ./par/proof/lnx3.bend as Lnx3
import ./par/proof/lar.bend as Lar
import ./par/proof/lar2.bend as Lar2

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

def Laws.plan_budget():
  {==}

def Laws.plan_units(t, b, beg, k, probe, r0, sn, fd):
  Pp.plan.units(t, b, beg, k, probe, r0, sn, fd)

def Laws.plan_tiles(t, b, beg, k, probe, r0, sn, fd):
  Pp.plan.tile(t, b, beg, k, probe, r0, sn, fd)

def Laws.plan_moves(t, b, beg, k, probe, r0, sn, fd):
  Pp.plan.move(t, b, beg, k, probe, r0, sn, fd)

def Laws.plan_backoff(t, b, beg, k, probe, r0, sn, fd, h):
  Pp.plan.k(t, b, beg, k, probe, r0, sn, fd, h)

def Laws.plan_probe(t, b, beg, k, probe, r0, sn, fd):
  Pp.plan.probe(t, b, beg, k, probe, r0, sn, fd)

def Laws.plan_spec_find(t, b, beg, k, probe, r0, sn, fd, h):
  Pp.plan.find(t, b, beg, k, probe, r0, sn, fd, h)

def Laws.plan_spec_seen(t, b, beg, k, probe, r0, spec, inb, out, stored, sout, fd, h):
  Pp.plan.spec(t, b, beg, k, probe, r0, spec, inb, out, stored, sout, fd, h)

def Laws.plan_rule3(t, b, beg, k, probe, r0, inb, out, stored, sout, fd, hs, hu):
  Pp.plan.r3(t, b, beg, k, probe, r0, inb, out, stored, sout, fd, hs, hu)

def Laws.plan_reset(t, b, beg, k, probe, r0, inb, out, stored, sout, fd, hs, hu):
  Pp.plan.reset(t, b, beg, k, probe, r0, inb, out, stored, sout, fd, hs, hu)

def Laws.plan_view(x, avail, size, eof, v, ha, he, hv):
  Pp.view.ok(x, avail, size, eof, v, ha, he, hv)

def Laws.plan_done(t, size, obs, fnd):
  Pp.plans.done(t, size, obs, fnd)

def Laws.resolve_lanes(ys, tw, ty, wl, hl, hwk, out, j, h):
  Rv.rmap.ok(ys, tw, ty, wl, hl, hwk, out, j, h)
