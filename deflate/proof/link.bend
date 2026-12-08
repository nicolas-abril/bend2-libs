# L2 link: the spec's pack and unpack (roundtrip.bend) against the packed
# model of proof/packed.bend. See PROOF-PLAN.md.
import Base
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../roundtrip.bend as R
import ../../byte-words/words.bend as Words

# Unpacking
# ---------

# From the model back to the list
# -------------------------------

# The law's bound
# ---------------
