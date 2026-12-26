# source_ends' proof (S6 liveness, deflate/PROOF-PLAN.md "source_ends"):
# the decoder's progress lemmas, a root of their own so that what the tar
# tool imports (gzip-frame/PROOF.bend) does not grow. No law is proved here
# yet. `bun tools/rchk.ts gzip-frame/PROOF.bend gzip-frame/PROOF-ENDS.bend`
# checks the gzip-frame gate's two roots in parallel.
import Base
# liveness (S6 source_ends, xgs 20): a block table's fast entries are the miss or take bits (lvt's TNB / TGO)
import ../deflate/proof/lvt.bend as Lvt
# the 48-bit lemma (lvx's TGX / RL / RDS: a symbol takes <= 48 bits; xgs 22)
import ../deflate/proof/lvx.bend as Lvx
# ffz's step with progress (ffp's FZP: a decoding step takes >= 1 bit, pos + k, k < 767)
import ../deflate/proof/ffp.bend as Ffp
# ffs's CP / DP with progress (ffq's CPQ / DPQ: a symbol takes >= 1 bit, pos + k, k < 767)
import ../deflate/proof/ffq.bend as Ffq
# ffz's loop and ffl's turns with progress (ffm's FZWP, ffn's FLWQ / CODESQ:
# from pos B0, KK bytes out, KK <= 766 c for c bits; CODESQ: c <= 48 k)
import ../deflate/proof/ffm.bend as Ffm
import ../deflate/proof/ffn.bend as Ffn
# window.bend's run with progress (lwa's numbers, budgets, stored copies and
# header phases; lwr's RUNQ: a run from a live reader is bad or ends in a
# state with c bits taken, KK <= 766 c bytes out, the reader within N + G;
# xgs 23)
import ../deflate/proof/lwa.bend as Lwa
import ../deflate/proof/lwr.bend as Lwr
# step 6 (xgs 24): the drive's lengths-only invariant and measure (gl1's ST,
# LS, NX, mu), and one drive step from a full output window or a short
# input lowering the measure by Q = 2^15 (gl2's NXF, NXB, NXM)
import ./proof/gl1.bend as Gl1
import ./proof/gl2.bend as Gl2
