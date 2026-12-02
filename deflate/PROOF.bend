# Proofs of LAWS.bend. The plan, the layers and what each has proven so far
# are in PROOF-PLAN.md.
import Base
import ./LAWS.bend as Laws
import ./roundtrip.bend as R
import ./proof/rtw.bend as Rw

# The law: rtw's RTP is RT.lv, which splits on c = U32.is_eq(level, 0) (level 0: top0's
# L0LAW.l; level != 0: entile11's LAW.gt0 with dfw4's PCKXQ and hb6's
# HB.gt0Y), from the chunks' room budgets at writer depth 18, which HR
# proves for every small input (room18's HRXQ).
def Laws.roundtrip(level, xs, ok):
  Rw.RTP(level, xs, ok)

# The stream law (draft, not yet a def: two missing pieces). proof/stl4's
#   S4.STREAM(level, bs, ok, big, Q, eQ, Cb, d, hd1, hq, hd2, e, he, he2, hqe, hC, h1023, bl)
# proves it with Q = Sp.p2(15n) (eQ = {==}), Cb = Lk.Bd(13n), d = 29n,
# e = 13n (hd1, hq, hd2, he, he2, hqe all {==}), given
#   bl: S1.BL(level, bs, [], Q, Cb), per batch bhbrb's BRH (proof/batchy,
#       proof/batch) and S1.BLEN (2 * the batch's output <= 3 * len(b) + Cb,
#       still pending in proof/batch); and
#   hC, h1023: two closed power-of-two facts (stl5's NOT YET).
# Once both exist:
#   def Laws.stream(level, bs, ok, big):
#     S4.STREAM(level, bs, ok, big, Sp.p2(15n), {==}, Lk.Bd(13n), 29n, {==}, {==}, {==}, 13n, {==}, {==}, {==}, HC, H1023, BL.all(level, bs, ok))
# The gzip law: not started (see PROOF-PLAN.md, "Top laws 2").
