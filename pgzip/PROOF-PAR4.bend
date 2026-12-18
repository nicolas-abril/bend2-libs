# The parallel decoder's proof, par/ (PAR-PLAN.md 10, step 3): the views
# run.bend gives the chain, as lrg's data (lvw0: run.bend's view sizes;
# lvw1: a region read with z's bytes as a view; lvw2: a batch's views and
# their facts VC, keys from a list; lvw4: cs_of's range and the constant
# facts; lvw5: VC and a view's own facts at look = 130048, d = 17).
# No law is proved here. Kept apart from PROOF-PAR5.bend so that neither
# checks lvk (see PAR-PLAN.md 8).
import Base
import ./par/proof/lvw0.bend as Lw0
import ./par/proof/lvw1.bend as Lw1
import ./par/proof/lvw2.bend as Lw2
import ./par/proof/lvw4.bend as Lw4
import ./par/proof/lvw5.bend as Lw5
