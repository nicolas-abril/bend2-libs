# The parallel decoder's proof, par/ (PAR-PLAN.md 5, step 10, item 2): the
# run of regions as data and its two equations (lrg: the regions built
# one from the one before over the views; lrun1: ja_loop and ch_res over
# them; lput2: BI and the reader's invariant at a region's end; lrun2:
# ac_list over their jobs; lrun3: the two joined from the
# first region; lvf, lvf2: step 11's lemma, the next region taken from
# the hit and four view facts; lrun4: the first region glued to ch_full's
# True branch; lhn1, lrun5: the run's regions within 2^32 jobs at 6 a
# region; lhn2: a region adds at most 6 jobs; lrun6: the two joined,
# lrun3's and lrun4's hn; lkey2: the first view's key from ch_at's hit;
# lws: the first region's window, FRR at FULT's window, step 4; lwin: the
# chain a run leaves, its window packed or due a cut, step 6).
# No law is proved here.
# `bun tools/rchk.ts pgzip/PROOF.bend pgzip/PROOF-PAR.bend
# pgzip/PROOF-PAR2.bend pgzip/PROOF-PAR3.bend pgzip/PROOF-BAD.bend
# pgzip/PROOF-PAR4.bend pgzip/PROOF-PAR5.bend` checks the seven roots of
# the pgzip gate in parallel (PAR-PLAN.md 8).
import Base
import ./par/proof/lvf.bend as Lvf
import ./par/proof/lvf2.bend as Lvf2
import ./par/proof/lrg.bend as Lrg
import ./par/proof/lrun1.bend as Lrun1
import ./par/proof/lput2.bend as Lput2
import ./par/proof/lrun2.bend as Lrun2
import ./par/proof/lrun3.bend as Lrun3
import ./par/proof/lrun4.bend as Lrun4
import ./par/proof/lhn1.bend as Lhn1
import ./par/proof/lrun5.bend as Lrun5
import ./par/proof/lhn2.bend as Lhn2
import ./par/proof/lrun6.bend as Lrun6
import ./par/proof/lkey2.bend as Lkey2
import ./par/proof/lws.bend as Lws
import ./par/proof/lwin.bend as Lwin
