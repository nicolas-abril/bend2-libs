# Proofs of LAWS.bend. The layers are in gralha-deflate's PROOF-PLAN.md
# ("Tar"): tar1..tar5 read each header and member back from the packed
# archive; px and hx do the same for pax-named members (the tool's
# archive), and head states what a reader needs of a member's head and
# of reading a member back; hck is the checksum check.
import Base
import ./LAWS.bend as Laws
import ./proof/tar5.bend as T5
import ./proof/hck.bend as Hck
import ./proof/head.bend as Hd

# The archive law: proof/tar5's TARc on a Data copy of the members (MDUP):
# header_at reads each member's header and the trailer from the packed
# archive, at pack_sized's depth, and walk_go collects the members.
def Laws.archive(ms, ok, big):
  T5.TARc(ms, T5.MDUP(ms), ok, big)

def Laws.bad_sum(arr, off, n, s148, sum, f, live, nz, e148, e356, ef, bad):
  Hck.BADS(arr, off, n, s148, sum, f, live, nz, e148, e356, ef, bad)

# The archive is bytes: proof/tar5's ARB on a Data copy of the members.
def Laws.archive_bytes(ms, ok):
  Hd.ARBc(ms, T5.MDUP(ms), ok)

def Laws.padding(n):
  Hd.PADL(n)

def Laws.padded(n):
  Hd.PADW(n)

def Laws.record_len(name, hb):
  Hd.RLEN(name, hb)

def Laws.head_len(name, size, hc, hb):
  Hd.HLEN(name, size, hc, hb)

def Laws.head_bytes(name, size, hc, hb):
  Hd.ECOK(name, size, hc, hb)

def Laws.head_magic(name, size, hc, hb):
  Hd.EMG(name, size, hc, hb)

# Reading back: proof/hx's HXN (a header) and HDRX (a pax block, then the
# header), proof/tar5's HDR0 (the trailer), from the member's bytes.
def Laws.read_header(d, hd, h2, xs, pre, name, data, rest, hx, off, hoff, q, hq, n, hn, room, hc, hb, hp):
  Hd.RDH(d, hd, h2, xs, pre, name, data, rest, hx, off, hoff, q, hq, n, hn, room, hc, hb, hp)

def Laws.read_pax(d, hd, h2, xs, pre, name, data, rest, hx, off, hoff, q, hq, n, hn, room, hc, hb, hp):
  Hd.RDX(d, hd, h2, xs, pre, name, data, rest, hx, off, hoff, q, hq, n, hn, room, hc, hb, hp)

def Laws.read_end(d, hd, h2, xs, pre, hx, off, hoff, q, hq, n, hn, room):
  Hd.RDE(d, hd, h2, xs, pre, hx, off, hoff, q, hq, n, hn, room)
