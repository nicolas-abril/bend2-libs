# The parallel decoder's proof, par/ (PAR-PLAN.md 5, step 10, item 2): the
# run of regions as data and its two equations (lrg: the regions built
# one from the one before over the views; lrun1: ja_loop and ch_res over
# them; lrun2: ac_list over their jobs; lrun3: the two joined from the
# first region). No law is proved here.
# `bun tools/rchk.ts pgzip/PROOF.bend pgzip/PROOF-PAR.bend
# pgzip/PROOF-PAR2.bend pgzip/PROOF-PAR3.bend pgzip/PROOF-BAD.bend` checks
# the five roots of the pgzip gate in parallel (PAR-PLAN.md 8).
import Base
import ./par/proof/lrg.bend as Lrg
import ./par/proof/lrun1.bend as Lrun1
import ./par/proof/lrun2.bend as Lrun2
import ./par/proof/lrun3.bend as Lrun3
