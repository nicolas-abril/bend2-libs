# The parallel decoder's proof, par/ (PAR-PLAN.md 10, step 6): the chain's
# invariant CW (lround's CI or lwin's CJ, the window a run leaves) kept
# through a round's non-hit cases (lcw1: CJ as data, one adv step; lcw2:
# the swap and the rounds at SOn, SNone and SGot's first step), and the
# rounds (lcr1: the measure's bounds, m < 4 + N and cps + |G| <= |out| at a
# chain going on; lcr2: the state between rounds Cz, its invariant CRI and
# measure, a round that is not a hit, ch_rounds and chain by induction up
# to a hit). No law is proved here.
import Base
import ./par/proof/lcw1.bend as Lcw1
import ./par/proof/lcw2.bend as Lcw2
import ./par/proof/lcr1.bend as Lcr1
import ./par/proof/lcr2.bend as Lcr2
