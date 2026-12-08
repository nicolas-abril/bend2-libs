# Proofs of LAWS.bend. The layers are in gralha-deflate's PROOF-PLAN.md
# ("Tar"): tar1..tar5 read each header and member back from the packed
# archive; px and hx do the same for pax-named members (the tool's
# archive); hck is the checksum check.
import Base
import ./LAWS.bend as Laws
import ./tar.bend as T
import ./proof/tar5.bend as T5
import ./proof/hx.bend as Hx
import ./proof/hck.bend as Hck

# The archive law: proof/tar5's TARc on a Data copy of the members (MDUP):
# header_at reads each member's header and the trailer from the packed
# archive, at pack_sized's depth, and walk_go collects the members.
def Laws.archive(ms, ok, big):
  T5.TARc(ms, T5.MDUP(ms), ok, big)

def Laws.bad_sum(arr, off, n, s148, sum, f, live, nz, e148, e356, ef, bad):
  Hck.BADS(arr, off, n, s148, sum, f, live, nz, e148, e356, ef, bad)
