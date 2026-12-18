# The parallel decoder's proof, par/ (PAR-PLAN.md 5, step 3's GX): the
# damaged file's lemmas (lfm, lfx: what a region decodes past a bad
# trailer; lgx, lvk, lbad, lend), for par_rejects (not stated). No law is
# proved here.
# `bun tools/rchk.ts pgzip/PROOF.bend pgzip/PROOF-PAR.bend
# pgzip/PROOF-PAR2.bend pgzip/PROOF-PAR3.bend pgzip/PROOF-BAD.bend
# pgzip/PROOF-PAR4.bend pgzip/PROOF-PAR5.bend` checks the seven roots of
# the pgzip gate in parallel (PAR-PLAN.md 8).
import Base
import ./par/proof/lfm.bend as Lfm
import ./par/proof/lfx.bend as Lfx
import ./par/proof/lgx.bend as Lgx
import ./par/proof/lbad.bend as Lbad
import ./par/proof/lvk.bend as Lvk
import ./par/proof/lend.bend as Lend
