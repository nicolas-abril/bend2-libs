# Proofs of LAWS.bend. The layers are in gralha-deflate's PROOF-PLAN.md
# ("Tar"): tar1..tar5 read each header and member back from the packed
# archive; px and hx do the same for pax-named members (the tool's
# archive), and head states what a reader needs of a member's head and
# of reading a member back; hck is the checksum check. wb and wh read a
# member's head the same way in a window (any array, stale past n).
import Base
import ./LAWS.bend as Laws
import ./proof/tar5.bend as T5
import ./proof/hck.bend as Hck
import ./proof/head.bend as Hd
import ./proof/cf3.bend as C3
import ./proof/ux5.bend as X5
import ./proof/wh.bend as Wh
import ./proof/dig.bend as DGT
import ./tar.bend as T
import ./SPEC.bend as U
import ../byte-words/lists.bend as BL
import ./proof/br7.bend as R7
import ./proof/bs_head.bend as BH
import ./proof/bh2.bend as BH2
import ./proof/bh5.bend as BH5
import ./proof/bh7.bend as BH7
import ./proof/bm4.bend as M4
import ./proof/bh16.bend as RH
import ./proof/bm5.bend as M5
import ./proof/bm6.bend as M6
import ./proof/bc11.bend as BC

# Every law is restated over the metadata model (T.Member{h: Hd.Mh,
# data}) and proved: headers in proof/bs*, bh*, records in br*, members
# and the archive in bm*, the spec's grammar (conforms) in bc*. The
# old statements' proofs (name-only members, T.NMember; tar5's TARc,
# head's ARBc RLEN HLEN ECOK EMG RDH RDX, wh's READ_HEAD, cf3's CONFu)
# still check below as lemmas, imported here.
def Laws.bad_sum(arr, off, n, s148, sum, f, live, nz, e148, e356, ef, bad):
  Hck.BADS(arr, off, n, s148, sum, f, live, nz, e148, e356, ef, bad)

def Laws.padding(n):
  Hd.PADL(n)

def Laws.padded(n):
  Hd.PADW(n)

# a record's length: proof/br7's RLN (its decimal below 128, a key below
# 16, a value below N = 1 + Bd(14): below Bd(15))
def Laws.record_len(key, val, hk, N, eN, hb):
  R7.RLN(key, val, hk, N, eN, hb)

# the head is bsdtar's: proof/bs_head's HEADN (the records, proof/br*; the
# 'x' and member blocks, proof/bs*; the bounds from h_okn)
def Laws.head_spec(h, N, eN, ok):
  BH.HEADN(h, N, eN, ok)

# the head is head_len bytes: proof/bh2's HLEN (bh1: every block 512 bytes)
def Laws.head_len(h, N, eN, ok):
  BH2.HLEN(h, N, eN, ok)

# the head's characters are bytes: proof/bh5's HBYTES (bh3, bh4: byte
# lists through SPEC's bsd_head)
def Laws.head_bytes(h, N, eN, ok):
  BH5.HBYTES(h, N, eN, ok)

# the head does not start with gzip's magic: proof/bh7's HMAGIC (bh6: the
# 'x' header's split, or an ASCII path's)
def Laws.head_magic(h, N, eN, ok):
  BH7.HMAGIC(h, N, eN, ok)

# the archive is bytes: proof/bm4's ARBS (every member's head by
# head_bytes, its data by mh_okn; bm1's ARB)
def Laws.archive_bytes(ms, N, eN, ok):
  M4.ARBS(ms, N, eN, ok)

# MArchive reads the archive as the members' entries: proof/bc11's CONF
# (each member's head is bsdtar's, read by bc10 as an MEntry, after an
# MPaxX for its records when it has some; bc1-bc9: fields, records, blocks)
def Laws.conforms(ms, N, eN, ok):
  BC.CONF(ms, N, eN, ok)

# Reading back the trailer: proof/head's RDE (tar5's HDR0).
def Laws.read_end(d, hd, h2, xs, pre, hx, off, hoff, q, hq, n, hn, room):
  Hd.RDE(d, hd, h2, xs, pre, hx, off, hoff, q, hq, n, hn, room)

# A zero block in a window: proof/wh's READ_END (proof/wb: an array is
# toArr of a Data tree, whose bytes unpack lists)
def Laws.read_end_at(arr, n, pre, rest, hx, big, off, hoff, q, hq):
  Wh.READ_END(arr, n, pre, rest, hx, big, off, hoff, q, hq)

# A member's head in a window: proof/bh16's RDHD, its core RHC at a depth
# with room; bs_head's HEADN makes the head SPEC's bsd_head: the main
# block alone (bh12's RHA) or an x block, records, padding and the main
# block (bh15's RHB, which reads the records' path and size)
def Laws.read_head(arr, n, pre, h, rest, hx, big, off, hoff, q, hq, N, eN, ok):
  RH.RDHD(arr, n, pre, h, rest, hx, big, off, hoff, q, hq, N, eN, ok)

# A member in a list packed at a depth with room: proof/bm6 (read_head's
# core RHC on the sized header; no x header: the header at off, RDHM; one:
# past the x header and records, RDXM)
def Laws.read_header(d, hd, h2, xs, pre, h, data, rest, hx, off, hoff, q, hq, n, hn, room, N, eN, ok, hp):
  M6.RDHM(d, hd, h2, xs, pre, h, data, rest, hx, off, hoff, q, hq, n, hn, room, N, eN, ok, hp)

def Laws.read_pax(d, hd, h2, xs, pre, h, data, rest, hx, off, hoff, q, hq, n, hn, room, N, eN, ok, hp):
  M6.RDXM(d, hd, h2, xs, pre, h, data, rest, hx, off, hoff, q, hq, n, hn, room, N, eN, ok, hp)

# tar x reads tar c's archive of metadata members: proof/bm5's ARC (bm2's
# walk, member by member, each head read by read_head at its offset)
def Laws.archive(ms, N, eN, ok, big):
  M5.ARC(ms, N, eN, ok, big)

# tar x reads ustar: proof/ux5's CMPu, by induction on the archive's Tar
# derivation (WX): each header SPEC accepts reads back through header_at
# (proof/ux3's HDR), hx_kind leaves an entry, skips a g header and names
# the entry after an x header by its records (proof/ux2's PXN), and two
# or more zero blocks read as the end (proof/ux4)
def Laws.complete(xs, es, v, big):
  X5.CMPu(xs, es, v, big)

# the digit helpers: proof/dig's L* lemmas
def Laws.divmod(x, d, h0, h1):
  DGT.Ldivmod(x, d, h0, h1)

def Laws.divr(x, d, h0, h1):
  DGT.Ldivr(x, d, h0, h1)

def Laws.size_len(v):
  DGT.Lsize_len(v)

def Laws.size_small(v, h):
  DGT.Lsize_small(v, h)

def Laws.dec64(v):
  DGT.Ldec64(v)

def Laws.dec64_digits(v):
  DGT.Ldec64_digits(v)

def Laws.dec64_back(v):
  DGT.Ldec64_back(v)
