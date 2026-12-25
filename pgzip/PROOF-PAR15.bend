# The parallel decoder's proof, par/ (PAR-PLAN.md 12): where a batch's
# rounds leave the chain (lce: with no views left it is at lcr2's Tq, the
# batch's last view in the input, lvq's lvt / lvh) and the start's batch
# (ld0: the chain through no regions is unchanged). No law is proved here.
import Base
import ./par/proof/lce.bend as Lce
import ./par/proof/ld0.bend as Ld0
