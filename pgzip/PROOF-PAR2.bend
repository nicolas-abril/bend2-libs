# The parallel decoder's proof, par/ (PAR-PLAN.md 5, step 10, item 2): the
# run of regions (lft's region from a true key, lok's good region on a
# valid file, the hit, ja_loop and ac_list over the regions). No law is
# proved here.
# `bun tools/rchk.ts pgzip/PROOF.bend pgzip/PROOF-PAR.bend
# pgzip/PROOF-PAR2.bend pgzip/PROOF-PAR3.bend pgzip/PROOF-BAD.bend
# pgzip/PROOF-PAR4.bend pgzip/PROOF-PAR5.bend` checks the seven roots of
# the pgzip gate in parallel (PAR-PLAN.md 8).
import Base
import ./par/proof/lhit1.bend as Lhit1
import ./par/proof/lhit2.bend as Lhit2
import ./par/proof/lmt1.bend as Lmt1
import ./par/proof/lmt2.bend as Lmt2
import ./par/proof/lkh.bend as Lkh
import ./par/proof/lft.bend as Lft
import ./par/proof/lhit3.bend as Lhit3
import ./par/proof/lmt3.bend as Lmt3
import ./par/proof/ljr1.bend as Ljr1
import ./par/proof/lmt4.bend as Lmt4
import ./par/proof/ljr2.bend as Ljr2
import ./par/proof/ljr3.bend as Ljr3
import ./par/proof/lnx1.bend as Lnx1
import ./par/proof/lnx2.bend as Lnx2
import ./par/proof/lnx3.bend as Lnx3
import ./par/proof/lar.bend as Lar
import ./par/proof/lar2.bend as Lar2
import ./par/proof/lok.bend as Lok
import ./par/proof/lok2.bend as Lok2
import ./par/proof/lrs.bend as Lrs
import ./par/proof/lrs2.bend as Lrs2
import ./par/proof/lrs3.bend as Lrs3
