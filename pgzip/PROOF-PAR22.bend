# The parallel decoder's proof, par/ (PAR-PLAN.md 12): a batch's end (lbe:
# the reads keep the invariant; the last read's run_b from QA, QB and QD).
# No law is proved here.
# (lrz is imported first: the same closure checks in ~350 s instead of
# ~505 s when lbe's own import order loads it; measured on one node, xpb 61)
import Base
import ./par/proof/lrz.bend as Lrz
import ./par/proof/lbe.bend as Lbe
