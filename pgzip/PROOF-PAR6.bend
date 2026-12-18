# The parallel decoder's proof, par/ (PAR-PLAN.md 10, step 6): the chain's
# invariant CW (lround's CI or lwin's CJ, the window a run leaves) kept
# through a round's non-hit cases (lcw1: CJ as data, one adv step; lcw2:
# the swap and the rounds at SOn, SNone and SGot's first step), and the
# rounds (lcr1: the measure's bounds, m < 4 + N and cps + |G| <= |out| at a
# chain going on; lcr2: the state between rounds Cz, its invariant CRI and
# measure, a round that is not a hit, ch_rounds and chain by induction up
# to a hit; lhy: lful3's cut cases and ch_full's flag False for the window
# y a run leaves; lhf: the hit round at flag False as a step with the
# measure down, and ch_rounds / chain up to a hit at flag True, RO2; lvr:
# the views left, lcr2's VR, as lrg's VC; lht: a hit at flag True from CI,
# gs4's RM at the chain's head, the hit's key and buffer check, ch_hit as
# lful3's two cases; lhj: the same from CJ, the window y a run leaves, as
# HTY through lhy's HT.y). No law is proved here.
import Base
import ./par/proof/lcw1.bend as Lcw1
import ./par/proof/lcw2.bend as Lcw2
import ./par/proof/lcr1.bend as Lcr1
import ./par/proof/lcr2.bend as Lcr2
import ./par/proof/lhy.bend as Lhy
import ./par/proof/lhf.bend as Lhf
import ./par/proof/lvr.bend as Lvr
import ./par/proof/lht.bend as Lht
import ./par/proof/lhj.bend as Lhj
