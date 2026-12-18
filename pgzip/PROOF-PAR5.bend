# The parallel decoder's proof, par/ (PAR-PLAN.md 10, step 3): a batch of
# run.bend's regions decoded through rt_tree, specs, st_list and found is
# the chain's list of the views (lvwr: a region decodes as its view;
# lvw3: the batch, BATCHK; step 11: lbt/lbt2, a batch's regions and
# where batches start). No law is proved here.
import Base
import ./par/proof/lvwr.bend as Lwr
import ./par/proof/lvw3.bend as Lw3
import ./par/proof/lbt2.bend as Lbt2
