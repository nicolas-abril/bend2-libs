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
import ./proof/cf3.bend as C3
import ./proof/ux5.bend as X5
import ./tar.bend as T
import ./SPEC.bend as U
import ../byte-words/lists.bend as BL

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

# tar c writes ustar: proof/cf3's CONFu (each member an Entry, after a
# PaxX for a long or magic name; the trailer an End) on a Data copy of
# the members; LAWS.bend's ents is cf3's
def CONF.e(c: List<&2, T5.Md>) -> {Laws.ents(T5.mup(c)) == C3.ents(T5.mup(c)) : List<&2, U.Ent>}:
  match c:
    case Nil{}:
      {==}
    case Con{T5.Md{+name, +data}, +t}:
      Equal.cong(List<&2, U.Ent>, List<&2, U.Ent>, l => U.Ent{48, BL.str_bytes(name), data} <> l, Laws.ents(T5.mup(t)), C3.ents(T5.mup(t)), CONF.e(t))

def CONF.m(-ms: List<&1, T.Member>, r: Sigma<&2, &2, List<&2, T5.Md>, c => {T5.mup(c) == ms : List<&1, T.Member>}>, +ok: {T.xmembers_ok(ms) == True{} : Bool}, +big: {BL.large(T.xarchive(ms)) == True{} : Bool}) -> U.Archive<T.xarchive(ms), Laws.ents(ms)>:
  match r:
    case (+c, +ec):
      +ok2 = Equal.trans(Bool, T.xmembers_ok(T5.mup(c)), T.xmembers_ok(ms), True{}, Equal.cong(List<&1, T.Member>, Bool, l => T.xmembers_ok(l), T5.mup(c), ms, ec), ok)
      +big2 = Equal.trans(Bool, BL.large(T.xarchive(T5.mup(c))), BL.large(T.xarchive(ms)), True{}, Equal.cong(List<&1, T.Member>, Bool, l => BL.large(T.xarchive(l)), T5.mup(c), ms, ec), big)
      %ec : U.Archive<T.xarchive(_), Laws.ents(ms)>
      %ec : U.Archive<T.xarchive(T5.mup(c)), Laws.ents(_)>
      %Equal.sym(List<&2, U.Ent>, Laws.ents(T5.mup(c)), C3.ents(T5.mup(c)), CONF.e(c)) : U.Archive<T.xarchive(T5.mup(c)), _>
      C3.CONFu(c, ok2, big2)

def Laws.conforms(ms, ok, big):
  CONF.m(ms, T5.MDUP(ms), ok, big)

# tar x reads ustar: proof/ux5's CMPu, by induction on the archive's Tar
# derivation (WX): each header SPEC accepts reads back through header_at
# (proof/ux3's HDR), hx_kind leaves an entry, skips a g header and names
# the entry after an x header by its records (proof/ux2's PXN), and two
# or more zero blocks read as the end (proof/ux4)
def Laws.complete(xs, es, v, big):
  X5.CMPu(xs, es, v, big)
