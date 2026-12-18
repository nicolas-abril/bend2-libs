# DRAFT for the owner's approval (xpb 34): the parallel decoder's
# completeness laws, over par/drive.bend's Drive (the trusted driver loop as
# a relation), not a concrete decoder function. They will move to
# pgzip/LAWS.bend once approved; nothing proves them yet.
import Base
import ../../deflate/SPEC.bend as S
import ../../gzip-frame/SPEC.bend as G
import ../../byte-words/lists.bend as BL
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/array.bend as Arr
import ./drive.bend as Dv

# On a valid gzip file z (out: its bytes), for any target tout and any
# regions a batch k, every drive from the decoder's start that did not fail
# wrote exactly out and ended at RDone; one that failed wrote a prefix of out.
law par_complete:
  for z: List<&2, U32>
  for out: List<&2, U32>
  for v: G.Gzip<z, out>
  for isb: {S.is_bytes(z) == True{} : Bool}
  for okz: {BL.large(z) == True{} : Bool}
  for ok: {BL.large(out) == True{} : Bool}
  for hz: {Nat.is_lt(Nat.mul(8n, Pk.lenn(z)), Arr.AR.P2(32n)) == True{} : Bool}
  for tout: U32
  for k: U32
  for got: List<&2, U32>
  for e: Dv.End
  for d: Dv.Drive<z, Dv.begin(z, tout, k), got, e>
  Dv.Right<out, got, e>

# On a valid gzip file, the decoder ends: some drive from its start ends
# without a failure (a driver that answers its reads cannot make it stop).
law par_ends:
  for z: List<&2, U32>
  for out: List<&2, U32>
  for v: G.Gzip<z, out>
  for isb: {S.is_bytes(z) == True{} : Bool}
  for okz: {BL.large(z) == True{} : Bool}
  for ok: {BL.large(out) == True{} : Bool}
  for hz: {Nat.is_lt(Nat.mul(8n, Pk.lenn(z)), Arr.AR.P2(32n)) == True{} : Bool}
  for tout: U32
  for k: U32
  Dv.Ends<z, Dv.begin(z, tout, k)>
