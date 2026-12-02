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
