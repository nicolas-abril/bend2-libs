# The parallel decoder's proof, par/ (PAR-PLAN.md 12): the first batch's
# rounds on a fresh chain (lvq2: lfst's FROUNDS over lvq's VRH). No law is
# proved here.
# (lvq is imported first: the same closure checks in ~345 s instead of
# ~500 s in lvq2's own import order; measured on one node, xpb 61)
import Base
import ./par/proof/lvq.bend as Lvq
import ./par/proof/lvq2.bend as Lvq2
