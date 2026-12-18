# The parallel decoder's proof, par/ (PAR-PLAN.md 5, step 10): the chain's
# rounds (adv, place, swap, ch_full, the round's records). No law is
# proved here.
# `bun tools/rchk.ts pgzip/PROOF.bend pgzip/PROOF-PAR.bend
# pgzip/PROOF-PAR2.bend pgzip/PROOF-PAR3.bend pgzip/PROOF-BAD.bend
# pgzip/PROOF-PAR4.bend pgzip/PROOF-PAR5.bend` checks the seven roots of
# the pgzip gate in parallel (PAR-PLAN.md 8).
import Base
import ./par/proof/lstepn.bend as Lsn
import ./par/proof/lround.bend as Lro
import ./par/proof/lplace.bend as Lpl
import ./par/proof/lmono.bend as Lmono
import ./par/proof/lmseg.bend as Lmseg
import ./par/proof/lmstep.bend as Lmstep
import ./par/proof/ladv.bend as Ladv
import ./par/proof/lons.bend as Lons
import ./par/proof/ladvn.bend as Ladvn
import ./par/proof/lrnd.bend as Lrnd
import ./par/proof/lswp.bend as Lswp
import ./par/proof/lswp2.bend as Lswp2
import ./par/proof/lnfl.bend as Lnfl
import ./par/proof/lhq.bend as Lhq
import ./par/proof/lrnx.bend as Lrnx
import ./par/proof/lful1.bend as Lful1
import ./par/proof/lful2.bend as Lful2
import ./par/proof/lful3.bend as Lful3
import ./par/proof/lput.bend as Lput
