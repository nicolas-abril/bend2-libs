# The file BendHub publishes: the library's proofs (PROOF.bend, which
# imports the code and LAWS.bend) and its file effects (io.bend), so the
# package carries all of them. Check the laws with `bend PROOF.bend`; this
# file also brings in the foreign effects, which a proof check rejects.
import Base
import ./PROOF.bend as Proof
import ./io.bend as IO
