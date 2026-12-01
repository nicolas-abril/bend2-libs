# The check of every distance 1..32768 that proof/tables.bend's distance
# lemmas take as hD. It runs the encoder's distance code 32768 times
# (about three minutes), so only the top proof imports this file.
import Base
import ./tables.bend as T

def dists() -> {T.chk(T.KD{}, U32.to_nat(32768), 1) == True{} : Bool}:
  {==}
