# The parallel decoder's proof, par/ (PAR-PLAN.md 10, step 6): the chain's
# invariant CW (lround's CI or lwin's CJ, the window a run leaves) kept
# through a round's non-hit cases (lcw1: CJ as data, one adv step; lcw2:
# the swap and the rounds at SOn, SNone and SGot's first step). No law is
# proved here.
import Base
import ./par/proof/lcw1.bend as Lcw1
import ./par/proof/lcw2.bend as Lcw2
